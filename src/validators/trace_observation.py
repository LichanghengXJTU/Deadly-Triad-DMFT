"""Bind the T rollout statistic to the actual incoming traces in either solver."""

from __future__ import annotations

import ast

from core.config_catalog import RLConfigSpec


# The optional output leaves direct step calls and their return tuples unchanged.
# Dividing first and using hypot avoids forming F**2 for a large finite trace.
_ARG = "trace_batch_rms: Optional[torch.Tensor] = None, "
_RESET = """    if trace_batch_rms is not None:
        trace_batch_rms.zero_()
"""
_INCOMING = """        if trace_batch_rms is not None:
            torch.hypot(trace_batch_rms, F_work / math.sqrt(batch_B), out=trace_batch_rms)
"""
_MEAN_RETRY = '''
                mean_key = trace_key.replace("_rms", "_norm")
                if not math.isfinite(pt[mean_key]):
                    pt[mean_key] = float((trace_scale * trace_unit.abs().mean()).item())'''


def _curve_fields(micro: bool) -> tuple[str, str]:
    terminal = "F_cur" if micro else "f_q"
    mean = "F_cur.abs().mean()" if micro else "torch.sum(w_q * f_q.abs())"
    old_rms = "F_cur.square().mean().sqrt()" if micro else "(w_q @ f_q.square()).sqrt()"
    old = f'''            pt["trace_norm"] = float({mean}.item())
            pt["trace_rms"] = float({old_rms}.item())'''
    # Within-learner RMS first. Macro observation weights apply after that reduction.
    avg = "trace_batch_rms.mean()" if micro else "w_q @ trace_batch_rms"
    second = "trace_unit.square().mean()" if micro else "w_q @ trace_unit.square()"
    new = f'''            # F_obs remains the terminal value used by the particle functional.
            pt["terminal_trace_norm"] = float({mean}.item())
            pt["trace_norm"] = float(({avg}).item())
            for trace_key, trace_values in (("terminal_trace_rms", {terminal}), ("trace_rms", trace_batch_rms)):
                trace_scale = trace_values.abs().amax().clamp_min(1e-300)
                trace_unit = trace_values / trace_scale
                pt[trace_key] = float((trace_scale * ({second}).sqrt()).item())'''
    return old, new


def _normalize_step(source: str, name: str) -> str:
    """Only recognize the real batch loop, ignoring subsequent sector loops."""
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        raise ValueError(f"Cannot parse the trace implementation: {exc}") from exc
    functions = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name]
    if len(functions) != 1:
        raise ValueError(f"Expected a single {name} in the implementation")
    fn = functions[0]
    loops = [n for n in fn.body if isinstance(n, ast.For)
             and ast.unparse(n.iter) in ("range(batch_B)", "range(int(batch_B))")]
    if len(loops) != 1 or loops[0].col_offset != 4:
        raise ValueError(f"{name} lacks one identifiable outer batch loop")
    loop = loops[0]
    writes = [n for n in ast.walk(loop) if isinstance(n, ast.Name)
              and isinstance(n.ctx, ast.Store) and n.id == "F_work"]
    initial = any(isinstance(n, ast.Name) and n.id == "F_work" and isinstance(n.ctx, ast.Store)
                  for stmt in fn.body if stmt.lineno < loop.lineno for n in ast.walk(stmt))
    if len(writes) != 1 or not initial:
        raise ValueError(f"{name} requires one follow-on update and an initial F_work")
    args = [a for a in fn.args.kwonlyargs if a.arg == "env_idx"]
    if len(args) != 1 or loop.body[0].lineno == loop.lineno:
        raise ValueError(f"Unsupported signature or inline batch loop in {name}")
    arg = args[0]
    lines = source.encode().splitlines(keepends=True)
    row = lines[arg.lineno - 1]
    lines[arg.lineno - 1] = row[:arg.col_offset] + _ARG.encode() + row[arg.col_offset:]
    lines[loop.lineno - 1] = _RESET.encode() + lines[loop.lineno - 1] + _INCOMING.encode()
    return b"".join(lines).decode()


def normalize_trace_observation(source: str, spec: RLConfigSpec, role: str) -> str:
    """Normalize a complete, bound source file. Rebinding may preserve only its slot."""
    if role not in ("micro", "macro"):
        raise ValueError("role must be micro or macro")
    if spec.sampling != "T" or not spec.has_emphatic_trace:
        return source
    micro = role == "micro"
    name = "microscopic_batch_step_gpu" if micro else "_ngq_functional_pushforward_step"
    initial = ('    F_cur = env_gpu["interest"][s_cur].clone() if has_trace else '
               'torch.ones((R_traj,), dtype=torch.float64, device=device)' if micro
               else '        z_q[:, -1] = env_gpu["interest"][s_q]')
    start = "    trace_batch_rms = F_cur.abs()" if micro else "        trace_batch_rms = z_q[:, -1].abs()"
    generator = "gen=gen," if micro else "gen=quad_gen,"
    old, new = _curve_fields(micro)
    # Fresh runs reuse the RMS scale if a finite trace sum overflows.
    # Keep the exact older observation block on a signed replay.
    if not micro and "# BEGIN_ROOT_WEIGHT_RETRY" in source:
        new += """
                if roots or (pt[trace_key] == 0.0 and pt[trace_key.replace("_rms", "_norm")] > 0.0):
                    pt[trace_key] = _ngq_scaled_rms(trace_values, w_q, roots)"""
    if micro and (new not in source or new + _MEAN_RETRY in source):
        new += _MEAN_RETRY
    # Strip the known inserts, then reconstruct them at the checked AST positions.
    # A modified insert leaves a reserved identifier and fails before execution.
    base = source.replace(_ARG, "").replace(_RESET, "").replace(_INCOMING, "")
    base = base.replace("\n" + start, "").replace("trace_batch_rms=trace_batch_rms, ", "")
    base = base.replace(new, old)
    if "trace_batch_rms" in base or "terminal_trace_" in base:
        raise ValueError("Unexpected T trace observation implementation")
    if base.count(initial) != 1 or base.count(old) != 1 or base.count(generator) != (1 if micro else 2):
        raise ValueError(f"Cannot locate the locked {role} trace initialization, calls or observations")
    result = _normalize_step(base, name)
    result = result.replace(initial, initial + "\n" + start)
    result = result.replace(generator, "trace_batch_rms=trace_batch_rms, " + generator)
    return result.replace(old, new)


def validate_trace_observation(source: str, spec: RLConfigSpec, role: str) -> tuple[bool, str]:
    """Fail preflight on missing, misplaced or altered T observations."""
    try:
        if normalize_trace_observation(source, spec, role) != source:
            return False, f"{role} must measure incoming rollout RMS separately from terminal F"
    except ValueError as exc:
        return False, str(exc)
    return True, "Trace observation agrees with the sampling protocol"
