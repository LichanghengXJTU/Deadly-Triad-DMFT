"""
5-Layer AST, Physics-Invariant, 4-Environment Smoke & Cross-Module Statistical Gatekeeper
for Microscopic MC (`micro_mc_impl.py`) & Macroscopic DMFT (`macro_dmft_impl.py`).

Enforces:
  1. Valid Python 3 AST syntax with zero dangerous OS/network/subprocess imports and zero `numpy`.
  2. Strict separation between Microscopic Monte Carlo (`micro_mc_impl.py`) and
     Macroscopic DMFT (`macro_dmft_impl.py`) — zero cross-import and zero shared state.
  3. Configuration-aware AST Physics & Semantic Audit:
       - Forbids hardcoded wrong non-E1 reset rates (`0.05` vs `RESET = 0.005`) and requires
         reading `env_gpu["reset"]` or `RESET`.
       - Requires dynamic `batched_exact_occupancy_gpu` whenever `"exact"` weight is active.
       - Requires active-sector updates across all movable sectors (`w, theta_pi, [y], [eta]`).
       - Requires deterministic closed-form `ClosedGaussianMacroDMFT` (with zero Monte Carlo
         `torch.rand`/`torch.randn`/`torch.randint` inside `ClosedGaussianMacroDMFT.step`)
         for `GAUSSIAN_10_STEP`.
  4. 4-Environment (`E1, E2, E3+, E3-`) Local PyTorch FP64 Smoke Test verifying multi-sector
     checkpoint shapes `(D_mov,)` / `(D_mov, D_mov)`, matrix symmetry, PSD eigenvalues, and
     solver backend routing (with bounded 4-thread BLAS/OpenMP and cross-process CPU slot guard).
  5. Pre-SSH Cross-Module Micro-vs-Macro Statistical Consistency Gatekeeper on `E1` & `E2`
     catching any micro-macro theory-code disconnect BEFORE remote GPU execution.
"""
from __future__ import annotations

import ast
import inspect
import subprocess
from pathlib import Path
from typing import Optional, Set, Tuple

from core.concurrency_guard import build_bounded_thread_env, validation_slot, validation_threads
from core.config_catalog import RLConfigSpec

FORBIDDEN_IMPORTS: Set[str] = {
    "numpy",
    "subprocess",
    "socket",
    "urllib",
    "requests",
    "httpx",
    "shutil",
    "ctypes",
    "pty",
}


def _check_td_d_transition(module, role, cell=None, seed=20261223, gap_probe=None):
    """Replay a nondegenerate TD/D batch against train_kernels.cu, using dense occupancy solves."""
    import torch

    dt, n, count, batch = torch.float64, 128, 32, 3
    eye = torch.eye(n, dtype=dt)
    uniform = torch.full((n,), 1 / n, dtype=dt)
    row = torch.arange(count)
    gamma, sig_pi, sig_mu = 0.91, 0.74, 1.08
    ew, ep, ef, em = 0.16, 0.09, 0.075, 0.10
    b_pi, b_mu = 0.04, 0.35
    trials = ((0, "E1", False), (1, "E2", False), (1, "E2", True))
    if cell is not None:
        assert role == "micro"
        batch, b_mu = cell["batch_B"], cell["delta_m"]
        gamma, sig_pi, sig_mu = cell["gamma"], cell["sigma_pi"], cell["sigma_mu"]
        ew, ep, ef, em = cell["eta_w"], cell["eta_pi"], cell["eta_f"], cell["eta_mu_track"]
        trials = ((module.ENV_NAMES.index(cell["env"]), cell["env"], False),)
    modes = (module.KC_MODE, module.KA_MODE)
    fields = torch.randn((4, count, n), dtype=dt, generator=torch.Generator().manual_seed(seed + 1))
    v, pi, mu, eta = (0.25 * fields[0], 0.23 * fields[1] + b_pi,
                      0.19 * fields[2] + b_mu, 1.13 + 0.15 * fields[3])
    s0, f0 = (row * 37 + 17) % n, torch.linspace(0.5, 1.4, count, dtype=dt)

    for e, name, shifted in trials:
        if gap_probe is not None:
            pi = torch.full_like(pi, gap_probe)
            mu = torch.full_like(mu, -gap_probe)
        if shifted:
            # An FP64 action near a huge common offset loses its O(1) noise.
            # With the same two policies the ratio stays 1 and the score is xi.
            sig_pi = sig_mu = 1.0
            b_pi = b_mu = 1e20
            pi = torch.full_like(pi, b_pi)
            mu = torch.full_like(mu, b_mu)
            cancelled = 0
        env = module.build_env_model(name, gamma, b_mu, sig_pi, sig_mu, torch.device("cpu"))

        def trans(m, sig):
            g = torch.special.ndtr((env["direction"] * m + env["bias"]) / (1 + sig**2)**0.5)
            return env["P0"] + g.unsqueeze(-1) * env["P_diff"]

        q = torch.linalg.solve(eye - trans(mu, sig_mu).mT + 1 / n, uniform)
        d = torch.linalg.solve(eye - gamma * trans(pi, sig_pi).mT, (1 - gamma) * uniform)
        interest = (1 - gamma) * uniform / q
        rng = torch.Generator().manual_seed(seed)
        s, f = s0, f0
        if module.SAMPLING_MODE == "T":
            s = torch.randint(n, (count,), generator=rng)
            f = interest[row, s]
        dw, dp, de = (torch.zeros_like(v) for _ in range(3))
        for _ in range(batch):
            if module.SAMPLING_MODE == "I":
                u = torch.rand(count, dtype=dt, generator=rng)
                s = (q.cumsum(1) <= u[:, None]).sum(1).clamp_max(n - 1)
            xi = torch.randn(count, dtype=dt, generator=rng)
            u0, u1, u2 = torch.rand((3, count), dtype=dt, generator=rng)
            a = mu[row, s] + sig_mu * xi
            residual = xi if shifted else a - pi[row, s]
            if shifted:
                cancelled += int(((a - pi[row, s]) == 0).sum())
            rho = sig_mu / sig_pi * torch.exp(0.5 * (xi.square() - (residual / sig_pi).square()))
            if e == 0:
                slope = (2 * (u1 < torch.special.ndtr(a)).to(dt) - 1) * 0.8
                t = ((1 - slope).square() + 4 * slope * u2).sqrt()
                sp = torch.where(u0 < 0.75, s, (2 * n * u2 / (1 - slope + t)).long())
                reward = torch.exp(-0.5 * (a - env["states"][s]).square())
            else:
                right = u2 < 0.1 + 0.8 * torch.special.ndtr(env["direction"][s] * a + env["bias"][s])
                local = s + (u1 < env["speed"][s]).long() * (2 * right.long() - 1)
                sp = torch.where(u0 < 0.005, (u2 * n).long(), local.clamp(0, n-1))
                reward = env["rewards"][sp]
            delta = reward + gamma * v[row, sp] - v[row, s]
            k = {"unit": 1, "fixed": 1 + 0.5 * env["states"][s], "exact": d[row, s] / q[row, s],
                 "trace": f, "learned": eta[row, s]}
            dw[row, s] += (ew / batch) * k[modes[0]] * rho * delta
            if gap_probe is not None:
                # Opposite tails have zero target mass in FP64, including
                # when subtracting the means overflows. The learned update
                # and the trace still have their successor contributions.
                assert not torch.count_nonzero(rho)
            else:
                dp[row, s] += (ep / batch) * k[modes[1]] * rho * delta * residual / sig_pi**2
            de[row, sp] += (ef / batch) * (interest[row, sp] + gamma * rho * eta[row, s] - eta[row, sp])
            f, s = interest[row, sp] + gamma * rho * f, sp

        args = dict(env_idx=e, env_gpu=env, gamma=gamma, sigma_pi=sig_pi, sigma_mu=sig_mu,
                    batch_B=batch, eta_w=ew, eta_pi=ep, eta_y=0.15, eta_f=ef, eta_mu_track=em,
                    gen=torch.Generator().manual_seed(seed))
        if role == "micro":
            w, p, m, _, y, state, trace = module.microscopic_batch_step_gpu(
                s_cur=s0.clone(), F_cur=f0.clone(), V_cur=v.clone(), Mpi_cur=pi.clone(),
                Mmu_cur=mu.clone(), Y_field_cur=None, Feta_cur=eta.clone() if "learned" in modes else None,
                **args)
            checks = {"critic": (w, dw), "actor": (p, dp), "behavior force": (m, torch.zeros_like(v))}
            if "learned" in modes:
                checks["learned"] = (y, de)
        else:
            cp, cm = pi - b_pi, mu - b_mu
            blocks = [v, cp, cm] + ([eta - 1] if "learned" in modes else []) + [f0[:, None]]
            state, z, am, ap = module._ngq_functional_pushforward_step(
                K_phi=eye, K_psi=eye, s_q=s0.clone(), z_q=torch.cat(blocks, 1), alpha_mu=1.0,
                alpha_pi_e0=b_pi, delta_m=b_mu, **args)
            pull = ep * 0.05
            if abs(am - (1 + em * (b_pi / b_mu - 1))) > 1e-13 or abs(ap - (b_pi + pull * (b_mu - b_pi))) > 1e-13:
                raise AssertionError("D offsets must track the same old pair")
            expected = [v + dw, cp + pull * (cm - cp) + dp, cm + em * (cp - cm)]
            if "learned" in modes:
                expected.append(eta - 1 + de)
            trace = z[:, -1]
            checks = {"NGQ particle": (z[:, :-1], torch.cat(expected, 1))}
        checks["successor"] = (state, s)
        if "trace" in modes:
            checks["follow-on trace"] = (trace, f)
        errors = {}
        for label, (actual, expected) in checks.items():
            diagnostic = f"{name} TD/D {label}"
            if shifted:
                diagnostic += (f" common offset {b_pi:.1e} lost {cancelled}/{batch * count} direct "
                               "residuals. Use (m_mu_s - m_pi_s) + sigma_mu*xi for rho and score")
            if cell is not None:
                diagnostic += f" cell={cell['cell_id']} seed={seed} gap_probe={gap_probe}"
            torch.testing.assert_close(actual, expected, rtol=5e-11, atol=5e-13,
                                       msg=lambda detail: f"{diagnostic} replay: {detail}")
            errors[label] = float((actual - expected).abs().max())
        if cell is not None:
            return dict(cell_id=cell["cell_id"], seed=seed, max_abs_error=errors)
        if shifted:
            actor = p if role == "micro" else z[:, n:2*n]
            return {
                "shock": b_pi, "expected_rho": 1.0,
                "naive_zero_residuals": cancelled, "draws": batch * count,
                "actor_max_abs_error": float((actor - dp).abs().max()),
                "actor_max_abs_reference": float(dp.abs().max()),
            }


def _replay_td_d_cells(module, cells):
    """CPU checks on nonconstant fields. These probe one batch, not a production run."""
    import math
    from unittest.mock import patch

    reports, tails = [], []
    if module.SAMPLING_MODE == "I":
        import torch
        cdf = torch.arange(1, 129, dtype=torch.float64) / 128
        draws = torch.tensor([0., 1/128, 63/128, 127/128], dtype=torch.float64)
        for law in (cdf, cdf.expand(len(draws), -1)):
            torch.testing.assert_close(module.sample_iid_states_gpu(law, draws), torch.tensor([0, 1, 63, 127]),
                                       msg="IID inverse CDF must use the first cumulative mass strictly above u")
    for i, cell in enumerate(cells):
        reports.append(_check_td_d_transition(module, "micro", cell, seed=72000 + i))
    for env in module.ENV_NAMES:
        cell = next(c for c in cells if c["env"] == env)
        for gap in (50., 1.e155, 9.5e307):
            record = _check_td_d_transition(module, "micro", cell, gap_probe=gap)
            tails.append(dict(record, gap_probe=gap))

    # A failing trajectory invalidates its entire batch. A finite dominant
    # trajectory is recorded but the raw curve continues.
    step = module.microscopic_batch_step_gpu
    faults = [(0, float("inf")), (1, float("nan")), (0, 1.e170), (1, 1.e100)]
    if "learned" in (module.KC_MODE, module.KA_MODE):
        faults.append((4, float("inf")))
    if "trace" in (module.KC_MODE, module.KA_MODE):
        faults.append((6, float("inf")))
    fault_records = []
    for block, value in faults:
        armed = True

        def injected(**kwargs):
            nonlocal armed
            outputs = step(**kwargs)
            if armed:
                outputs[block].view(32, -1)[7, 0] = value
                armed = False
            return outputs

        with patch.object(module, "microscopic_batch_step_gpu", injected):
            out = module.run_micro_mc_condition(
                env_name="E1", feat_kind="G", N_dim=64, R_traj=32, T_horizon=4, batch_B=2,
                gamma=0.9, delta_m=0.2, sigma_pi=0.85, sigma_mu=1.0, eta_w=0.15,
                eta_pi=0.08, seed=4891, device_str="cpu")
        failed, split = out["numerical_overflow_t"], out["empirical_breakdown_t"]
        cause = out["failure"]
        context = f"Injected block={block}, value={value}, trajectory=7, t=2. Got {cause}, t={failed}, split={split}."
        if value == 1.e100:
            assert split == 2 and failed is None and len(out["curve"]) == 3, context
            assert out["first_split_dominance"]["blocks"]["joint"]["trajectory_index"] == 7, context
        else:
            assert failed == 2 and len(out["curve"]) == 1 and list(out["checkpoints"]) == [0], context
            if not math.isfinite(value):
                assert cause["first_trajectory"] == 7 and cause["count"] == 1, context
        fault_records.append(dict(block=block, value=str(value), numerical_overflow_t=failed,
                                  split_t=split, failure=cause))
    return dict(random_field_batches=reports, opposite_tail_batches=tails, fault_injections=fault_records)


def _has_actor_score_scale(tree: ast.Module) -> bool:
    """Track explicit powers of sigma_pi in the actor increment.

    The likelihood ratio and the sampled action are separate inputs to the
    score. Their own sigma dependence cannot supply the actor's denominator.
    Check the scatter source rather than a spelling anywhere in the module.
    """
    degree = {"sigma_pi": 1}

    def power(node):
        if isinstance(node, ast.Name):
            return degree.get(node.id, 0)
        if isinstance(node, (ast.UnaryOp, ast.Subscript)):
            return power(node.operand if isinstance(node, ast.UnaryOp) else node.value)
        if isinstance(node, ast.IfExp):
            return power(node.body) or power(node.orelse)
        if isinstance(node, ast.BinOp):
            a, b = power(node.left), power(node.right)
            if isinstance(node.op, ast.Mult):
                return a + b
            if isinstance(node.op, ast.Div):
                return a - b
            if isinstance(node.op, ast.Pow):
                return exponent(node.right) * a
            return a if a == b else 0
        if isinstance(node, ast.Call):
            fn = node.func
            key = fn.attr if isinstance(fn, ast.Attribute) else getattr(fn, "id", "")
            args = list(node.args)
            if isinstance(fn, ast.Attribute) and not (
                isinstance(fn.value, ast.Name) and fn.value.id in ("math", "torch")
            ):
                args.insert(0, fn.value)
            if key == "where" and len(args) == 3:
                return power(args[1]) or power(args[2])
            if key in ("tensor", "as_tensor", "float", "to", "view", "unsqueeze",
                       "reshape", "contiguous", "clone", "expand", "squeeze") and args:
                return power(args[0])
            if key in ("square", "reciprocal") and args:
                return (2 if key == "square" else -1) * power(args[0])
            if key == "pow" and len(args) == 2:
                return power(args[0]) * exponent(args[1])
            if key in ("mul", "div") and len(args) == 2:
                return power(args[0]) + (1 if key == "mul" else -1) * power(args[1])
        return 0

    def exponent(node):
        try:
            value = ast.literal_eval(node)
        except (ValueError, TypeError):
            return 0
        return value if isinstance(value, (int, float)) else 0

    marks = []
    lines = (n for n in ast.walk(tree) if isinstance(n, (ast.Assign, ast.AnnAssign, ast.Call)))
    for node in sorted(lines, key=lambda n: (n.lineno, n.col_offset)):
        if isinstance(node, ast.Call):
            fn = node.func
            if (isinstance(fn, ast.Attribute) and fn.attr in ("scatter_add_", "scatter_add")
                    and isinstance(fn.value, ast.Name) and fn.value.id == "dC_pi"):
                src = node.args[2] if len(node.args) >= 3 else next((
                    k.value for k in node.keywords if k.arg == "src"), None)
                marks.append(power(src))
            continue
        for target in node.targets if isinstance(node, ast.Assign) else [node.target]:
            if isinstance(target, ast.Name):
                degree[target.id] = 0 if target.id in ("a", "rho", "delta", "ka_val") else power(node.value)
    # Other valid accumulator names get the independent batch replay as well.
    return all(x == -2 for x in marks) if marks else -2 in degree.values()


class ComputeCodeValidator:
    def __init__(self, python_bin: str):
        self.python_bin = python_bin

    def validate_ast(
        self,
        code: str,
        required_fn: str,
        forbidden_cross_module: str,
        label: str,
    ) -> Tuple[bool, str]:
        try:
            tree = ast.parse(code)
        except SyntaxError as exc:
            return False, f"[{label}] Python SyntaxError: {exc}"

        found_fn = False
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    root_mod = alias.name.split(".")[0]
                    if root_mod in FORBIDDEN_IMPORTS or root_mod == forbidden_cross_module:
                        return False, f"[{label}] Forbidden import '{alias.name}' (pure PyTorch FP64 & strict isolation required)!"
            elif isinstance(node, ast.ImportFrom):
                mod = (node.module or "").split(".")[0]
                if mod in FORBIDDEN_IMPORTS or mod == forbidden_cross_module:
                    return False, f"[{label}] Forbidden from-import '{node.module}'!"
            elif isinstance(node, ast.FunctionDef) and node.name == required_fn:
                found_fn = True

        if not found_fn:
            return False, f"[{label}] Required locked entrypoint `{required_fn}` is missing!"
        return True, f"[{label}] AST security & zero-cross-import lock passed."

    def validate_micro_semantics(self, slot_code: str, spec: RLConfigSpec) -> Tuple[bool, str]:
        try:
            tree = ast.parse(slot_code)
        except SyntaxError as exc:
            return False, f"[MicroSemantic] SyntaxError in slot_code: {exc}"

        fn_node: Optional[ast.FunctionDef] = None
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name == "microscopic_batch_step_gpu":
                fn_node = node
                break
        if fn_node is None:
            return False, "[MicroSemantic] `slot_code` must define top-level `def microscopic_batch_step_gpu(...)`!"
        if len(tree.body) != 1:
            return False, "[MicroSemantic] Only the microscopic step function belongs in the slot."

        expected_kwonly = {
            "env_idx", "env_gpu", "s_cur", "F_cur", "V_cur", "Mpi_cur", "Mmu_cur",
            "Y_field_cur", "Feta_cur", "gamma", "sigma_pi", "sigma_mu", "batch_B",
            "eta_w", "eta_pi", "eta_y", "eta_f", "eta_mu_track", "gen",
        }
        actual_names = {a.arg for a in fn_node.args.args} | {a.arg for a in fn_node.args.kwonlyargs}
        missing_args = sorted(expected_kwonly - actual_names)
        if missing_args:
            return False, f"[MicroSemantic] `microscopic_batch_step_gpu` is missing required arguments: {missing_args}"

        called_funcs: Set[str] = set()
        uses_env_reset = ("RESET" in slot_code)
        scatter_targets: Set[str] = set()

        for node in ast.walk(fn_node):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "get":
                if node.args and isinstance(node.args[0], ast.Constant) and node.args[0].value == "reset":
                    if len(node.args) >= 2 and isinstance(node.args[1], ast.Constant):
                        val = node.args[1].value
                        if isinstance(val, (int, float)) and abs(float(val) - 0.005) > 1e-9:
                            return (
                                False,
                                f"[MicroSemantic] FATAL RESET BUG: `env_gpu.get('reset', {val})` uses wrong fallback `{val}` instead of `RESET = 0.005`! Use `float(env_gpu['reset'])`.",
                            )
            if isinstance(node, ast.Subscript):
                sl = node.slice
                if isinstance(sl, ast.Constant) and sl.value == "reset":
                    uses_env_reset = True
            if isinstance(node, ast.Assign):
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name) and "reset" in tgt.id.lower():
                        if isinstance(node.value, ast.Constant) and isinstance(node.value.value, (int, float)):
                            if abs(float(node.value.value) - 0.005) > 1e-9:
                                return (
                                    False,
                                    f"[MicroSemantic] FATAL RESET BUG: `{tgt.id} = {node.value.value}` hardcodes wrong reset probability (benchmark `model.cuh` requires `RESET = 0.005`)!",
                                )
            if isinstance(node, ast.Compare):
                if isinstance(node.left, ast.Name) and node.left.id == "u0":
                    for cmp_op, comp in zip(node.ops, node.comparators):
                        if isinstance(cmp_op, (ast.Lt, ast.LtE)) and isinstance(comp, ast.Constant) and isinstance(comp.value, (int, float)):
                            cval = float(comp.value)
                            if abs(cval - 0.75) > 1e-6 and abs(cval - 0.005) > 1e-9:
                                return (
                                    False,
                                    f"[MicroSemantic] Suspicious hardcoded `u0 < {cval}` in environment transition! Non-E1 reset rate must use `reset_prob = float(env_gpu['reset'])` (`0.005`).",
                                )
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
                def _is_one_const(n_ast: ast.AST) -> bool:
                    return (
                        isinstance(n_ast, ast.Constant)
                        and isinstance(n_ast.value, (int, float))
                        and not isinstance(n_ast.value, bool)
                        and abs(float(n_ast.value) - 1.0) < 1e-9
                    )

                def _mentions_feta(n_ast: ast.AST) -> bool:
                    return any(isinstance(sub, ast.Name) and sub.id == "Feta_cur" for sub in ast.walk(n_ast))

                if (_is_one_const(node.left) and _mentions_feta(node.right)) or (
                    _is_one_const(node.right) and _mentions_feta(node.left)
                ):
                    return (
                        False,
                        "[MicroSemantic] FATAL DOUBLE-OFFSET BUG: Detected `1.0 + Feta_cur...`! "
                        "`Feta_cur` passed to `microscopic_batch_step_gpu` ALREADY equals `1.0 + C_eta @ K_psi`. "
                        "Use `Feta_cur.gather(1, s_b.unsqueeze(1)).squeeze(1)` directly WITHOUT adding `1.0`!",
                    )

            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name):
                    called_funcs.add(node.func.id)
                elif isinstance(node.func, ast.Attribute):
                    called_funcs.add(node.func.attr)
                    if node.func.attr == "scatter_add_" and isinstance(node.func.value, ast.Name):
                        scatter_targets.add(node.func.value.id)

        if not uses_env_reset:
            return (
                False,
                "[MicroSemantic] Non-E1 environment transition must read `env_gpu['reset']` (or `RESET = 0.005`) for random state reset!",
            )

        if "exact" in (spec.kc, spec.ka) and "batched_exact_occupancy_gpu" not in called_funcs:
            return (
                False,
                f"[MicroSemantic] Configuration {spec.config_id} has `(kc, ka) = ({spec.kc}, {spec.ka})`, so `microscopic_batch_step_gpu` MUST compute dynamic per-iteration occupancy `batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi)`!",
            )

        if "scatter_add_" not in called_funcs:
            return False, "[MicroSemantic] `microscopic_batch_step_gpu` must accumulate state charge increments via `scatter_add_`!"
        for req_t in ("dC_w", "dC_pi"):
            if req_t not in scatter_targets:
                return False, f"[MicroSemantic] Missing `scatter_add_` update on `{req_t}`!"
        if spec.has_aux_y and "dC_y" not in scatter_targets:
            return False, f"[MicroSemantic] Solver `{spec.solver}` requires `dC_y.scatter_add_(...)` for auxiliary vector `y_n`!"
        if spec.has_learned_eta and "dC_eta" not in scatter_targets:
            return False, f"[MicroSemantic] Multiplier `learned` requires `dC_eta.scatter_add_(1, sp_b.unsqueeze(1), ...)` for `eta_n`!"

        return True, "[MicroSemantic] Physics & active-sector AST invariants verified."

    def validate_macro_semantics(self, slot_code: str, spec: RLConfigSpec) -> Tuple[bool, str]:
        try:
            tree = ast.parse(slot_code)
        except SyntaxError as exc:
            return False, f"[MacroSemantic] SyntaxError in slot_code: {exc}"

        if spec.dmft_route == "GAUSSIAN_10_STEP":
            cls_node: Optional[ast.ClassDef] = None
            for node in tree.body:
                if isinstance(node, ast.ClassDef) and node.name == "ClosedGaussianMacroDMFT":
                    cls_node = node
                    break
            if cls_node is None:
                return False, "[MacroSemantic] `GAUSSIAN_10_STEP` slot must define `class ClosedGaussianMacroDMFT`!"
            if len(tree.body) != 1:
                return False, "[MacroSemantic] Only the Gaussian solver class belongs in the slot."

            methods = {n.name: n for n in cls_node.body if isinstance(n, ast.FunctionDef)}
            has_runtime_base = any(
                (isinstance(b, ast.Name) and b.id == "_LockedGaussianRuntimeBase") for b in cls_node.bases
            )
            if not has_runtime_base or any(name in methods for name in (
                "__init__", "predict_observables", "refresh_dynamic_behavior_kernel", "_update_vs_diagnostics",
                "_moments_to_cond", "_apply_linear_behavior_coupling_on_moments",
            )):
                return False, "[MacroSemantic] Preserve the locked Gaussian runtime and inherited methods."
            req_methods = ("total_moments", "step")
            for req_m in req_methods:
                if req_m not in methods:
                    return False, f"[MacroSemantic] `ClosedGaussianMacroDMFT` is missing required method `{req_m}`!"

            forbidden_mc_calls = {"rand", "randn", "randint", "rand_like", "randn_like", "_ngq_functional_pushforward_step"}
            class_calls: Set[str] = set()
            for m_name, m_node in methods.items():
                if m_name == "__init__":
                    continue
                for node in ast.walk(m_node):
                    if isinstance(node, ast.Call):
                        if isinstance(node.func, ast.Name):
                            class_calls.add(node.func.id)
                        elif isinstance(node.func, ast.Attribute):
                            class_calls.add(node.func.attr)
                    elif isinstance(node, ast.While):
                        for sub_n in ast.walk(node):
                            if isinstance(sub_n, ast.Call) and isinstance(sub_n.func, ast.Name) and sub_n.func.id == "single_step_excess_radial_var_runtime":
                                return (
                                    False,
                                    "[MacroSemantic] `single_step_excess_radial_var_runtime` MUST be called inside a single `if self.max_vs < ...:` check once per `step()`, NEVER inside a `while` loop!",
                                )
                    elif isinstance(node, ast.ExceptHandler):
                        if node.type is None:
                            return (
                                False,
                                f"[MacroSemantic] Bare `except:` in `ClosedGaussianMacroDMFT.{m_name}` is FORBIDDEN (silently masks tensor/API errors)! Only catch `FloatingPointError` if needed.",
                            )
                        if isinstance(node.type, ast.Name) and node.type.id in ("Exception", "BaseException"):
                            return (
                                False,
                                f"[MacroSemantic] Broad `except {node.type.id}:` in `ClosedGaussianMacroDMFT.{m_name}` is FORBIDDEN (silently masks tensor/API bugs and triggers wrong pole-continuation backend)! Only catch `FloatingPointError`.",
                            )

            bad_mc = sorted(class_calls & forbidden_mc_calls)
            if bad_mc:
                return (
                    False,
                    f"[MacroSemantic] THEORY-CODE DISCONNECT: `ClosedGaussianMacroDMFT` contains Monte Carlo random sampling calls {bad_mc}! Must solve deterministic closed DMFT equations.",
                )

            if spec.sampling in ("M", "T") and "propagate_markov_bridge_runtime" not in class_calls:
                return (
                    False,
                    f"[MacroSemantic] Configuration {spec.config_id} has Markov sampling `{spec.sampling}`, so `ClosedGaussianMacroDMFT` MUST propagate state-conditional moments via `propagate_markov_bridge_runtime`!",
                )
            if spec.sampling == "I" and "propagate_iid_gaussian_runtime" not in class_calls:
                return (
                    False,
                    f"[MacroSemantic] Configuration {spec.config_id} has i.i.d. sampling `I`, so `ClosedGaussianMacroDMFT` MUST propagate moments via `propagate_iid_gaussian_runtime`!",
                )
            if spec.sampling == "M" and "exact_zero_phase0" not in slot_code:
                return (
                    False,
                    f"[MacroSemantic] Configuration {spec.config_id} has continuing Markov sampling `M`, so `ClosedGaussianMacroDMFT.step()` MUST include the tiny-mass phase-0 merge guard (`if ((not self.exact_zero_phase0) or self.has_eta or self.has_y or self.has_beta) and 0.0 < float(self.p0_vec.sum().item()) < 1e-4 ...`) to prevent underflow cancellation on `E2`!",
                )
            if "project_psd_sym_torch" not in class_calls:
                return (
                    False,
                    "[MacroSemantic] `ClosedGaussianMacroDMFT.total_moments()` must project total covariance onto the symmetric PSD cone via `project_psd_sym_torch(...)`!",
                )
            return True, "[MacroSemantic] Deterministic ClosedGaussianMacroDMFT & multi-sector bridge AST verified."

        fn_map = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        if len(tree.body) != 1 or "_ngq_functional_pushforward_step" not in fn_map:
            return False, "[MacroSemantic] Define only _ngq_functional_pushforward_step. Step 11 weights are locked."
        if "RESET" not in slot_code and '"reset"' not in slot_code and "'reset'" not in slot_code:
            return False, "[MacroSemantic] `_ngq_functional_pushforward_step` must use `env_gpu['reset']` (`0.005`), never hardcoded `0.05`!"
        if spec.sampling == "T":
            pf_node = fn_map["_ngq_functional_pushforward_step"]
            pre_loop_stmts = []
            for st_node in pf_node.body:
                if isinstance(st_node, ast.For):
                    break
                pre_loop_stmts.append(st_node)
            pre_loop_src = "\n".join(
                (ast.get_source_segment(slot_code, st_n) or "") for st_n in pre_loop_stmts
            )
            if "randint" not in pre_loop_src:
                return (
                    False,
                    "[MacroSemantic] `SAMPLING_MODE == 'T'` requires resetting each outer batch start state via "
                    "`s_work = torch.randint(0, S, (Q,), dtype=torch.int64, device=device, generator=gen)` "
                    "BEFORE the `batch_B` loop in `_ngq_functional_pushforward_step`!",
                )
            if spec.has_emphatic_trace:
                uncond_zq_fwork = False
                fwork_from_interest = False
                for st_n in pre_loop_stmts:
                    if isinstance(st_n, ast.Assign):
                        tgts = [t.id for t in st_n.targets if isinstance(t, ast.Name)]
                        if "F_work" in tgts:
                            rhs_s = ast.get_source_segment(slot_code, st_n.value) or ""
                            if "z_q" in rhs_s and "SAMPLING_MODE" not in rhs_s:
                                uncond_zq_fwork = True
                            if "interest" in rhs_s:
                                fwork_from_interest = True
                    elif isinstance(st_n, ast.If):
                        for sub_n in ast.walk(st_n):
                            if isinstance(sub_n, ast.Assign):
                                tgts = [t.id for t in sub_n.targets if isinstance(t, ast.Name)]
                                if "F_work" in tgts:
                                    rhs_s = ast.get_source_segment(slot_code, sub_n.value) or ""
                                    if "interest" in rhs_s:
                                        fwork_from_interest = True
                if uncond_zq_fwork or not fwork_from_interest:
                    reset_expr = (
                        "gather_state_vec_gpu(interest_cur, s_work).clone()"
                        if spec.behavior in ("T", "D") else "env_gpu['interest'][s_work].clone()"
                    )
                    return (
                        False,
                        "[MacroSemantic] FATAL `SAMPLING_MODE == 'T'` TRACE BUG: In `_ngq_functional_pushforward_step`, "
                        f"`F_work` MUST be reset to `{reset_expr}` at the start of every outer batch "
                        "(BEFORE the `batch_B` loop) when `SAMPLING_MODE == 'T'` — NEVER carry `F_work = z_q[:, -1].clone()` across outer batches!",
                    )
        return True, "[MacroSemantic] Non-Gaussian Quenched Cramér functional operator AST verified."

    def validate_parameter_mathematics(
        self,
        full_code: str,
        slot_code: str,
        role: str,
        spec: RLConfigSpec,
    ) -> Tuple[bool, str]:
        """
        AST Parameter-Mathematics Auditor verifying exact alignment of mathematical constants,
        scaling powers, variance prefactors, baseline offsets, and dynamic behavior laws against
        the reference CUDA/Python RL classification kernel (`catalog.py`, `train_kernels.cu`, `model.cuh`).
        """
        try:
            full_tree = ast.parse(full_code)
            slot_tree = ast.parse(slot_code)
        except SyntaxError as exc:
            return False, f"[ParamMath:{role}] SyntaxError: {exc}"

        from validators.trace_observation import validate_trace_observation
        valid_trace, diagnostic = validate_trace_observation(full_code, spec, role)
        if not valid_trace:
            return False, f"[ParamMath:{role}] {diagnostic}"

        if role == "macro" and spec.sampling == "I" and spec.dmft_route == "GAUSSIAN_10_STEP":
            for test in (node for node in ast.walk(full_tree) if isinstance(node, ast.Compare)):
                terms = [test.left, *test.comparators]
                if any(isinstance(t, ast.Attribute) and t.attr in ("p0_sc", "p1_sc") for t in terms):
                    if any(isinstance(t, ast.Constant) and isinstance(t.value, (float, int))
                           and 0 < t.value < 1 for t in terms):
                        return False, f"[ParamMath:macro] Discarded positive IID phase mass on line {test.lineno}"

        top_consts = {}
        for node in full_tree.body:
            if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
                if isinstance(node.value, ast.Constant) and isinstance(node.value.value, (int, float, str)):
                    top_consts[node.targets[0].id] = node.value.value

        if top_consts.get("S") != 128:
            return False, f"[ParamMath:{role}] State count `S` must be 128, got {top_consts.get('S')!r}!"
        for name, expected in {
            "CONFIG_ID": spec.config_id, "OBJECTIVE_MODE": spec.objective, "SOLVER_MODE": spec.solver,
            "BEHAVIOR_MODE": spec.behavior, "SAMPLING_MODE": spec.sampling,
            "KC_MODE": spec.kc, "KA_MODE": spec.ka,
        }.items():
            if top_consts.get(name) != expected:
                return False, f"[ParamMath:{role}] Expected {name}={expected!r} for {spec.config_id}."
        reset_c = top_consts.get("RESET")
        if not isinstance(reset_c, (int, float)) or abs(float(reset_c) - 0.005) > 1e-12:
            return False, f"[ParamMath:{role}] Non-E1 reset constant `RESET` must be 0.005 (`model.cuh`), got {reset_c!r}!"

        if (
            "sqrt(float(m_bulk))" not in full_code
            and "sqrt(float(N_dim))" not in full_code
            and "sqrt(N_dim)" not in full_code
        ):
            return False, f"[ParamMath:{role}] Missing high-dimensional feature scaling `1 / sqrt(N)` in feature table!"

        if "torch.float32" in full_code or "float32" in slot_code:
            return (
                False,
                f"[ParamMath:{role}] Forbidden `float32` downcast detected! Pure FP64 (`torch.float64`) is mandatory across all micro/macro operators.",
            )

        slot_calls: Set[str] = set()
        slot_num_consts: Set[float] = set()
        for node in ast.walk(slot_tree):
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name):
                    slot_calls.add(node.func.id)
                elif isinstance(node.func, ast.Attribute):
                    slot_calls.add(node.func.attr)
            elif isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
                slot_num_consts.add(float(node.value))

        is_particle_step = (role == "micro") or (role == "macro" and spec.dmft_route != "GAUSSIAN_10_STEP")
        if is_particle_step:
            for node in ast.walk(slot_tree):
                if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                        and node.func.attr == "where" and len(node.args) == 3):
                    try:
                        branches = tuple(ast.literal_eval(arg) for arg in node.args[1:])
                    except (ValueError, TypeError):
                        continue
                    if branches in ((0.8, -0.8), (-0.8, 0.8)):
                        return False, f"[ParamMath:{role}] E1 slope requires two FP64 tensor branches (torch.full_like)."
            if spec.behavior != "B":
                for node in ast.walk(slot_tree):
                    if isinstance(node, ast.Assign) and any(
                        isinstance(t, ast.Name) and "rho" in t.id.lower() for t in node.targets
                    ):
                        for op in ast.walk(node.value):
                            if (
                                isinstance(op, ast.Call) and isinstance(op.func, ast.Attribute)
                                and (op.func.attr in ("clamp_max", "clamp_max_") or (
                                    op.func.attr in ("clamp", "clamp_")
                                    and any(k.arg == "max" for k in op.keywords)
                                ))
                            ):
                                return False, f"[ParamMath:{role}] Do not clip the Gaussian likelihood ratio or its logarithm."
            if "batch_B" not in slot_code:
                return False, f"[ParamMath:{role}] Step update in `{spec.config_id}` must normalize batch increments by `1 / batch_B`!"
            if not _has_actor_score_scale(slot_tree):
                return (
                    False,
                    f"[ParamMath:{role}] Actor policy-gradient score in `{spec.config_id}` MUST divide by `sigma_pi^2` (`sig_pi2 = sigma_pi * sigma_pi`), never omit `1 / sigma_pi^2`!",
                )

            if spec.behavior == "B":
                if not any(abs(c - 0.25) < 1e-9 or abs(c - 0.75) < 1e-9 for c in slot_num_consts):
                    return (
                        False,
                        f"[ParamMath:{role}] Behavior `B` (`{spec.config_id}`) must use exact mixture weight `eps_mix = 0.25` (`1 - eps_mix = 0.75`)!",
                    )
                if "sigma_mu" not in slot_code or "sigma_pi" not in slot_code:
                    return (
                        False,
                        f"[ParamMath:{role}] Behavior `B` (`{spec.config_id}`) density ratio must retain BOTH `1 / sigma_pi` and `1 / sigma_mu` Gaussian prefactors!",
                    )
                if (
                    "max=4.0" in slot_code
                    or "max = 4.0" in slot_code
                    or "1.0 / eps" in slot_code
                    or "1 / eps" in slot_code
                ):
                    return (
                        False,
                        f"[ParamMath:{role}] Behavior `B` (`{spec.config_id}`) contains forbidden `max=4.0` or `1/eps` bound (tight upper bound is `1/(1 - eps) = 4/3`, NEVER `1/eps = 4`)!",
                    )

            if spec.behavior in ("B", "T", "D") and "batched_behavior_laws_gpu" not in slot_calls:
                return (
                    False,
                    f"[ParamMath:{role}] Configuration `{spec.config_id}` (`behavior={spec.behavior}`) has a policy-dependent behavior law, "
                    "so the step function MUST call `batched_behavior_laws_gpu(env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu)` "
                    "to update `(q_n, q_cdf_n, interest_n)` dynamically every outer step (`train_kernels.cu:161-168`)!",
                )

            if spec.behavior == "D" and role == "macro":
                if not any(abs(c - 0.05) < 1e-9 for c in slot_num_consts):
                    return (
                        False,
                        f"[ParamMath:{role}] Behavior `D` (`{spec.config_id}`) must apply pull-back coefficient `0.05` (`pull_r = eta_pi * 0.05`)!",
                    )

        if spec.has_learned_eta:
            if "1.0 +" not in full_code and "1 +" not in full_code:
                return (
                    False,
                    f"[ParamMath:{role}] `learned` emphasis weight (`{spec.config_id}`) must include baseline offset `1.0 +` (`f_eta = 1 + Psi^T eta / sqrt(M)`)!",
                )

        if role == "macro" and spec.dmft_route == "GAUSSIAN_10_STEP":
            has_quad_mult = ("(sw * sw)" in full_code or "sw ** 2" in full_code) and (
                "(sa * sa)" in full_code or "sa ** 2" in full_code
            )
            if not has_quad_mult:
                return (
                    False,
                    f"[ParamMath:{role}] Macroscopic single-step noise covariance kernel must scale quadratically in `(k_c^2, k_c k_a, k_a^2)` (`sw * sw`, `sw * sa`, `sa * sa`)!",
                )
            if spec.behavior in ("B", "T", "D") and "refresh_dynamic_behavior_kernel" not in full_code:
                return (
                    False,
                    f"[ParamMath:{role}] Macroscopic solver for `behavior={spec.behavior}` must dynamically update `(P_mu_n, q_mu_n)` via `refresh_dynamic_behavior_kernel()`!",
                )

        return True, f"[ParamMath:{role}] All parameter-mathematics constants, scaling powers & dynamic behavior invariants verified."

    def run_local_smoke_test(self, compute_dir: Path, role: str, spec: Optional[RLConfigSpec] = None) -> Tuple[bool, str]:
        """
        Runs a 4-environment (`E1, E2, E3+, E3-`) PyTorch FP64 smoke test verifying
        multi-sector checkpoint dimensions, matrix symmetry, PSD eigenvalues, and backend routing.
        """
        n_mov = 2
        if spec is not None:
            n_mov = 2 + (1 if spec.has_tracked_beta else 0) + (1 if spec.has_aux_y else 0) + (1 if spec.has_learned_eta else 0)
        expect_closed = (spec is not None and spec.dmft_route == "GAUSSIAN_10_STEP")
        threads = validation_threads(role == "macro" and expect_closed and spec.sampling == "M")
        expect_frozen_ngq_alpha_mu = (
            spec is not None
            and spec.dmft_route != "GAUSSIAN_10_STEP"
            and (not spec.has_tracked_beta)
        )
        dz_ngq = n_mov * 128 + (1 if (spec is not None and spec.has_emphatic_trace) else 0)
        # With zero initial charges, beta_1=0 and beta_2=eta_mu*pi_1
        # pathwise. NGQ reweights at n+1, so its raw particles are tested separately.
        check_d_moments = (
            "    first, second = res['checkpoints'][1], res['checkpoints'][2]\n"
            "    pi, beta = slice(128, 256), slice(256, 384)\n"
            "    assert abs(first['alpha_pi_e0'] - 0.05*0.08*0.20) < 1e-13\n"
            "    assert abs(first['alpha_mu'] - 0.90) < 1e-13\n"
            "    assert abs(second['alpha_mu'] - (0.90**2 + 0.10*0.05*0.08)) < 1e-13\n"
            "    torch.testing.assert_close(first['cbar'][beta], torch.zeros(128, dtype=torch.float64), rtol=0, atol=1e-12)\n"
            "    torch.testing.assert_close(second['cbar'][beta], 0.1*first['cbar'][pi], rtol=1e-8, atol=1e-11)\n"
            "    torch.testing.assert_close(second['Vc'][beta,beta], 0.01*first['Vc'][pi,pi], rtol=1e-8, atol=1e-10)\n"
        ) if spec and spec.behavior == "D" and (role == "micro" or expect_closed) else ""

        if role == "micro":
            test_code = (
                "import sys, math, warnings, torch\n"
                f"torch.set_num_threads({threads})\n"
                "warnings.filterwarnings('ignore')\n"
                f"sys.path.insert(0, {str(compute_dir)!r})\n"
                "import micro_mc_impl as m\n"
                f"exp_dim = {n_mov * 128}\n"
                "for env_nm in ('E1', 'E2', 'E3+', 'E3-'):\n"
                "    res = m.run_micro_mc_condition(\n"
                "        env_name=env_nm, feat_kind='G', N_dim=32, R_traj=64, T_horizon=20,\n"
                "        batch_B=5, gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00,\n"
                "        eta_w=0.15, eta_pi=0.08, seed=12345, device_str='cpu'\n"
                "    )\n"
                "    assert len(res['curve']) == 5, f'{env_nm}: unexpected curve len {len(res[\"curve\"])}'\n"
                "    assert math.isfinite(res['final_cbar_norm']), f'{env_nm}: non-finite cbar norm'\n"
                "    ck = res['checkpoints'][max(res['checkpoints'].keys())]\n"
                f"    if {spec is not None!r}:\n"
                "        assert ck['cbar'].shape == (exp_dim,), f\"{env_nm}: cbar shape {ck['cbar'].shape} != ({exp_dim},)\"\n"
                "        assert ck['Vc'].shape == (exp_dim, exp_dim), f\"{env_nm}: Vc shape {ck['Vc'].shape} != ({exp_dim}, {exp_dim})\"\n"
                "    sym_err = float((ck['Vc'] - ck['Vc'].T).abs().max().item())\n"
                "    assert sym_err < 1e-10, f'{env_nm}: Vc asymmetric {sym_err}'\n"
                + check_d_moments
                + "_orig_beh_laws = getattr(m, 'batched_behavior_laws_gpu', None)\n"
                "_orig_ex_occ = getattr(m, 'batched_exact_occupancy_gpu', None)\n"
                "def _unit_beh_laws(eg, mpi, mmu, gam, sp, sm):\n"
                "    _q1 = torch.full((128,), 1.0 / 128.0, dtype=torch.float64)\n"
                "    _qc1 = torch.cumsum(_q1, dim=0); _qc1[-1] = 1.0\n"
                "    _i1 = torch.ones((128,), dtype=torch.float64)\n"
                "    return _q1, _qc1, _i1\n"
                "def _unit_ex_occ(eg, mpi, *a, **kw):\n"
                "    return torch.ones_like(mpi)\n"
                "if _orig_beh_laws is not None: m.batched_behavior_laws_gpu = _unit_beh_laws\n"
                "if _orig_ex_occ is not None: m.batched_exact_occupancy_gpu = _unit_ex_occ\n"
                "if getattr(m, 'BEHAVIOR_MODE', '') == 'B':\n"
                "    _rb = 16384\n"
                "    _eg_b = m.build_env_model('E2', 0.0, 0.70, 0.45, 1.50, torch.device('cpu'))\n"
                "    _eg_b['rewards'] = torch.ones((128,), dtype=torch.float64)\n"
                "    _eg_b['fixed_mult'] = torch.ones((128,), dtype=torch.float64)\n"
                "    _eg_b['interest'] = torch.ones((128,), dtype=torch.float64)\n"
                "    _eg_b['q'] = torch.full((128,), 1.0 / 128.0, dtype=torch.float64)\n"
                "    _gn_b = torch.Generator(device='cpu').manual_seed(20261211)\n"
                "    _dw_b, _dpi_b, _, _, _, _, _ = m.microscopic_batch_step_gpu(\n"
                "        env_idx=1, env_gpu=_eg_b,\n"
                "        s_cur=torch.zeros((_rb,), dtype=torch.int64),\n"
                "        F_cur=torch.ones((_rb,), dtype=torch.float64),\n"
                "        V_cur=torch.zeros((_rb, 128), dtype=torch.float64),\n"
                "        Mpi_cur=torch.zeros((_rb, 128), dtype=torch.float64),\n"
                "        Mmu_cur=torch.full((_rb, 128), 0.70, dtype=torch.float64),\n"
                "        Y_field_cur=torch.ones((_rb, 128), dtype=torch.float64),\n"
                "        Feta_cur=torch.ones((_rb, 128), dtype=torch.float64),\n"
                "        gamma=0.0, sigma_pi=0.45, sigma_mu=1.50, batch_B=1,\n"
                "        eta_w=1.0, eta_pi=1.0, eta_y=1.0, eta_f=1.0, eta_mu_track=0.10, gen=_gn_b\n"
                "    )\n"
                "    _rho_b = _dw_b.sum(dim=1)\n"
                "    _mean_rho = float(_rho_b.mean().item())\n"
                "    _max_rho = float(_rho_b.max().item())\n"
                "    _mean_score = float(_dpi_b.sum(dim=1).mean().item())\n"
                "    assert abs(_mean_rho - 1.0) < 0.035 and 1.10 < _max_rho <= (4.0 / 3.0) + 1e-6 and abs(_mean_score) < 0.08, (\n"
                "        f'FATAL BEHAVIOR_MODE=\"B\" IMPORTANCE-SAMPLING BUG: E_mu[rho]={_mean_rho:.4f} (expected 1.0), '\n"
                "        f'max(rho)={_max_rho:.4f} (expected in (1.10, 4/3]), E_mu[rho*score]={_mean_score:.4f} (expected 0.0)! '\n"
                "        'Ensure u_mix < 0.25 samples from mu_0 (else pi) AND include BOTH 1/sigma prefactors: '\n"
                "        'p_pi = (1.0 / sigma_pi) * torch.exp(-0.5 * ((a - m_pi_s) / sigma_pi) ** 2) and '\n"
                "        'p_mu0 = (1.0 / sigma_mu) * torch.exp(-0.5 * ((a - m_mu_s) / sigma_mu) ** 2) in '\n"
                "        'rho = p_pi / torch.clamp(0.75 * p_pi + 0.25 * p_mu0, min=1e-30).'\n"
                "    )\n"
                "# Analytical Probe A: 1/sigma_pi^2 actor scaling & dynamic q_{mu_n} sensitivity\n"
                "_rp = 4096\n"
                "_eg_p = m.build_env_model('E2', 0.0, 0.0, 0.80, 0.80, torch.device('cpu'))\n"
                "_eg_p['rewards'] = torch.ones((128,), dtype=torch.float64)\n"
                "_eg_p['fixed_mult'] = torch.ones((128,), dtype=torch.float64)\n"
                "_eg_p['interest'] = torch.ones((128,), dtype=torch.float64)\n"
                "def _actor_var_at_sig(sig_v, fmult_scale=1.0):\n"
                "    _eg_loc = dict(_eg_p)\n"
                "    _eg_loc['sigma_pi'] = sig_v\n"
                "    _eg_loc['sigma_mu'] = sig_v\n"
                "    _eg_loc['fixed_mult'] = torch.full((128,), fmult_scale, dtype=torch.float64)\n"
                "    if _orig_beh_laws is not None:\n"
                "        m.batched_behavior_laws_gpu = lambda eg, mpi, mmu, gam, sp, sm: (\n"
                "            torch.full((128,), 1.0 / 128.0, dtype=torch.float64),\n"
                "            torch.linspace(1.0 / 128.0, 1.0, 128, dtype=torch.float64),\n"
                "            torch.full((128,), fmult_scale, dtype=torch.float64),\n"
                "        )\n"
                "    _g_loc = torch.Generator(device='cpu').manual_seed(20261220)\n"
                "    _dw_l, _dpi_l, _, _, _, _, _ = m.microscopic_batch_step_gpu(\n"
                "        env_idx=1, env_gpu=_eg_loc,\n"
                "        s_cur=torch.zeros((_rp,), dtype=torch.int64),\n"
                "        F_cur=torch.full((_rp,), fmult_scale, dtype=torch.float64),\n"
                "        V_cur=torch.zeros((_rp, 128), dtype=torch.float64),\n"
                "        Mpi_cur=torch.zeros((_rp, 128), dtype=torch.float64),\n"
                "        Mmu_cur=torch.zeros((_rp, 128), dtype=torch.float64),\n"
                "        Y_field_cur=torch.ones((_rp, 128), dtype=torch.float64),\n"
                "        Feta_cur=torch.full((_rp, 128), fmult_scale, dtype=torch.float64),\n"
                "        gamma=0.0, sigma_pi=sig_v, sigma_mu=sig_v, batch_B=1,\n"
                "        eta_w=1.0, eta_pi=1.0, eta_y=1.0, eta_f=1.0, eta_mu_track=0.10, gen=_g_loc\n"
                "    )\n"
                "    return float(_dw_l.sum(dim=1).square().mean().item()), float(_dpi_l.sum(dim=1).square().mean().item())\n"
                "_vw8, _va8 = _actor_var_at_sig(0.80, 1.0)\n"
                "_vw4, _va4 = _actor_var_at_sig(0.40, 1.0)\n"
                "assert 3.4 < (_va4 / max(_va8, 1e-30)) < 4.6, (\n"
                "    f'FATAL 1/sigma_pi^2 SCALING BUG: halving sigma_pi (0.8->0.4) at rho=1 must quadruple actor second moment '\n"
                "    f'(expected ratio ~4.0, got {_va4 / max(_va8, 1e-30):.4f})!'\n"
                ")\n"
                "if getattr(m, 'KA_MODE', '') in ('fixed', 'trace', 'learned'):\n"
                "    _, _va_k2 = _actor_var_at_sig(0.80, 2.0)\n"
                "    assert 3.85 < (_va_k2 / max(_va8, 1e-30)) < 4.15, (\n"
                "        f'FATAL k_a^2 QUADRATIC MULTIPLIER BUG: doubling k_a must quadruple actor second moment (got {_va_k2 / max(_va8, 1e-30):.4f})!'\n"
                "    )\n"
                "if _orig_beh_laws is not None: m.batched_behavior_laws_gpu = _orig_beh_laws\n"
                "if _orig_ex_occ is not None: m.batched_exact_occupancy_gpu = _orig_ex_occ\n"
                "if getattr(m, 'BEHAVIOR_MODE', '') in ('B', 'T', 'D'):\n"
                "    assert hasattr(m, 'batched_behavior_laws_gpu'), 'Missing batched_behavior_laws_gpu helper!'\n"
                "    _q_neg, _, _ = m.batched_behavior_laws_gpu(_eg_p, torch.full((2, 128), -2.5, dtype=torch.float64), torch.full((2, 128), -2.5, dtype=torch.float64), 0.995, 0.80, 1.00)\n"
                "    _q_pos, _, _ = m.batched_behavior_laws_gpu(_eg_p, torch.full((2, 128), 2.5, dtype=torch.float64), torch.full((2, 128), 2.5, dtype=torch.float64), 0.995, 0.80, 1.00)\n"
                "    _dq_l1 = float((_q_pos[0] - _q_neg[0]).abs().sum().item())\n"
                "    assert _dq_l1 > 1e-2, f'Dynamic behavior q_{{mu_n}} failed to respond to policy shift (L1 diff={_dq_l1})!'\n"
                "print('SMOKE_MICRO_4ENV_OK', f'D={ck[\"cbar\"].shape[0]}', round(res['curve'][-1]['w_norm'], 6), round(res['curve'][-1]['theta_norm'], 6))\n"
            )
        else:
            test_code = (
                "import sys, math, warnings, torch\n"
                f"torch.set_num_threads({threads})\n"
                "warnings.filterwarnings('ignore')\n"
                f"sys.path.insert(0, {str(compute_dir)!r})\n"
                "import macro_dmft_impl as d\n"
                f"exp_dim = {n_mov * 128}\n"
                "for env_nm in ('E1', 'E2', 'E3+', 'E3-'):\n"
                "    res = d.run_macro_dmft_condition(\n"
                "        env_name=env_nm, feat_kind='G', N_dim=32, R_traj=64, T_horizon=20,\n"
                "        batch_B=5, gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00,\n"
                "        eta_w=0.15, eta_pi=0.08, Q_particles=256, seed=54321, device_str='cpu'\n"
                "    )\n"
                "    assert len(res['curve']) == 5, f'{env_nm}: unexpected curve len {len(res[\"curve\"])}'\n"
                f"    if {expect_closed!r}:\n"
                "        assert res['solver_backend'] == 'CLOSED_GAUSSIAN_10_STEP', f\"{env_nm}: wrong backend {res['solver_backend']} (step() returned False prematurely!)\"\n"
                "    ck = res['checkpoints'][max(res['checkpoints'].keys())]\n"
                f"    if {spec is not None!r}:\n"
                "        assert ck['cbar'].shape == (exp_dim,), f\"{env_nm}: cbar shape {ck['cbar'].shape} != ({exp_dim},)\"\n"
                "        assert ck['Vc'].shape == (exp_dim, exp_dim), f\"{env_nm}: Vc shape {ck['Vc'].shape} != ({exp_dim}, {exp_dim})\"\n"
                "    sym_err = float((ck['Vc'] - ck['Vc'].T).abs().max().item())\n"
                "    assert sym_err < 1e-10, f'{env_nm}: Vc asymmetric {sym_err}'\n"
                "    min_ev = float(torch.linalg.eigvalsh(0.5 * (ck['Vc'] + ck['Vc'].T)).min().item())\n"
                "    assert min_ev >= -1e-9, f'{env_nm}: Vc not PSD min_ev={min_ev}'\n"
                + check_d_moments
                + f"if {expect_closed!r}:\n"
                "    _eg = d.build_env_model('E3+', 0.90, 0.20, 0.85, 1.00, torch.device('cpu'))\n"
                "    _kp = torch.eye(128, dtype=torch.float64)\n"
                "    _sv = d.ClosedGaussianMacroDMFT(env_gpu=_eg, K_phi=_kp, K_psi=_kp, gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00, eta_w=0.15, eta_pi=0.08, batch_B=5, Q_particles=64)\n"
                "    if getattr(_sv, 'use_two_phase', False):\n"
                "        if _sv.is_markov:\n"
                "            _sv.p0_vec = torch.full((128,), 0.5 / 128.0, dtype=torch.float64)\n"
                "            _sv.p1_vec = torch.full((128,), 0.5 / 128.0, dtype=torch.float64)\n"
                "            _sv.mu0_mat = torch.zeros((128, _sv.D), dtype=torch.float64)\n"
                "            _sv.mu1_mat = torch.ones((128, _sv.D), dtype=torch.float64)\n"
                "            _sv.W0_ten = torch.zeros((128, _sv.D, _sv.D), dtype=torch.float64)\n"
                "            _sv.W1_ten = torch.zeros((128, _sv.D, _sv.D), dtype=torch.float64)\n"
                "        else:\n"
                "            _sv.p0_sc, _sv.p1_sc = 0.5, 0.5\n"
                "            _sv.mu0_vec = torch.zeros((_sv.D,), dtype=torch.float64)\n"
                "            _sv.mu1_vec = torch.ones((_sv.D,), dtype=torch.float64)\n"
                "            _sv.W0_mat = torch.zeros((_sv.D, _sv.D), dtype=torch.float64)\n"
                "            _sv.W1_mat = torch.zeros((_sv.D, _sv.D), dtype=torch.float64)\n"
                "        _cb_t, _vc_t = _sv.total_moments()\n"
                "        assert abs(float(_cb_t[0].item()) - 0.5) < 1e-9, f'Two-phase total_moments mean bug: got {float(_cb_t[0].item())} != 0.5'\n"
                "        assert abs(float(_vc_t[0, 0].item()) - 0.25) < 1e-9, f'Two-phase total_moments Law-of-Total-Covariance bug (computed cbar before adding phase-0?): got Vc[0,0]={float(_vc_t[0, 0].item())} != 0.25'\n"
                "        # Analytical Probe B: Exact Two-Phase `step()` Exit-Moment Conservation (`1/(1 - alpha0)` test on E3+)\n"
                "        _eg2 = d.build_env_model('E3+', 0.90, 0.20, 0.85, 1.00, torch.device('cpu'))\n"
                "        _eg1 = d.build_env_model('E3+', 0.90, 0.20, 0.85, 1.00, torch.device('cpu'))\n"
                "        _eg1['has_zero_atom'] = False\n"
                "        _eg1['has_low_reward_phase'] = False\n"
                "        _sv_2p = d.ClosedGaussianMacroDMFT(env_gpu=_eg2, K_phi=_kp, K_psi=_kp, gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00, eta_w=0.15, eta_pi=0.08, batch_B=5, Q_particles=128)\n"
                "        _sv_1p = d.ClosedGaussianMacroDMFT(env_gpu=_eg1, K_phi=_kp, K_psi=_kp, gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00, eta_w=0.15, eta_pi=0.08, batch_B=5, Q_particles=128)\n"
                "        assert _sv_2p.step() and _sv_1p.step(), 'Origin step() returned False unexpectedly on E3+'\n"
                "        _err_cb_2p = float((_sv_2p.cbar - _sv_1p.cbar).abs().max().item())\n"
                "        _err_vc_2p = float((_sv_2p.Vc - _sv_1p.Vc).abs().max().item())\n"
                "        assert _err_cb_2p < 1e-9 and _err_vc_2p < 1e-9, (\n"
                "            f'FATAL TWO-PHASE EXIT-MOMENT CONSERVATION BUG (missing 1/(1 - alpha0) normalization in step()?): '\n"
                "            f'|cbar_2phase - cbar_1phase|_inf={_err_cb_2p:.3e}, |Vc_2phase - Vc_1phase|_inf={_err_vc_2p:.3e}!'\n"
                "        )\n"
                "        if d.SAMPLING_MODE == 'I' and d.BEHAVIOR_MODE == 'D':\n"
                "            # Probe a representable survivor below machine epsilon relative to the active mass.\n"
                "            tiny = 2.0 ** -108\n"
                "            _sv_2p.p0_sc, _sv_2p.p1_sc = tiny, 1.0 - tiny\n"
                "            _sv_2p.refresh_dynamic_behavior_kernel()\n"
                "            expected = tiny * _sv_2p.alpha0\n"
                "            assert 0.0 < expected < tiny and _sv_2p.step(), 'Invalid rare-phase transition'\n"
                "            assert abs(_sv_2p.p0_sc / expected - 1) < 1e-12, 'Frozen or lost IID zero phase'\n"
                "            _, weights, _, _ = d.evaluate_closed_gaussian_observables_runtime(_sv_2p)\n"
                "            assert abs(float(weights[weights < tiny].sum()) / expected - 1) < 1e-12, 'Missing return mass'\n"
                "    # Analytical Probe C: Dynamic Behavior Kernel Refresh (`BEHAVIOR_MODE in (\"B\", \"T\", \"D\")`)\n"
                "    if getattr(d, 'BEHAVIOR_MODE', '') in ('B', 'T', 'D'):\n"
                "        _eg_dyn = d.build_env_model('E2', 0.90, 0.20, 0.85, 1.00, torch.device('cpu'))\n"
                "        _sv_dyn = d.ClosedGaussianMacroDMFT(env_gpu=_eg_dyn, K_phi=_kp, K_psi=_kp, gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00, eta_w=0.15, eta_pi=0.08, batch_B=5, Q_particles=64)\n"
                "        _q_init = _sv_dyn.env['q'].clone()\n"
                "        if getattr(_sv_dyn, 'has_beta', False):\n"
                "            _om = _sv_dyn.off_map['theta_mu']\n"
                "            _sv_dyn.cbar[_om : _om + 128] = 2.0\n"
                "        else:\n"
                "            _sv_dyn.cbar[128:256] = 2.0\n"
                "        _sv_dyn.refresh_dynamic_behavior_kernel()\n"
                "        _dq_mac = float((_sv_dyn.env['q'] - _q_init).abs().sum().item())\n"
                "        assert _dq_mac > 1e-2, f'Macro refresh_dynamic_behavior_kernel failed to update env[\"q\"] (L1 diff={_dq_mac})!'\n"
                f"if {expect_frozen_ngq_alpha_mu!r}:\n"
                "    _eg_a = d.build_env_model('E1', 0.90, 0.20, 0.85, 1.00, torch.device('cpu'))\n"
                "    _kp_a = torch.eye(128, dtype=torch.float64)\n"
                "    _sq_a = torch.zeros((8,), dtype=torch.int64)\n"
                f"    _zq_a = torch.zeros((8, {dz_ngq}), dtype=torch.float64)\n"
                "    _gn_a = torch.Generator(device='cpu').manual_seed(42)\n"
                "    _, _, _amu_next, _ = d._ngq_functional_pushforward_step(\n"
                "        env_idx=0, env_gpu=_eg_a, K_phi=_kp_a, K_psi=_kp_a, s_q=_sq_a, z_q=_zq_a,\n"
                "        alpha_mu=1.0, alpha_pi_e0=0.0, gamma=0.90, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.00,\n"
                "        batch_B=5, eta_w=0.15, eta_pi=0.08, eta_y=0.15, eta_f=0.08, eta_mu_track=0.10, gen=_gn_a\n"
                "    )\n"
                "    assert abs(float(_amu_next) - 1.0) < 1e-12, (\n"
                "        f'FATAL FROZEN BEHAVIOR BUG: BEHAVIOR_MODE={d.BEHAVIOR_MODE!r} has frozen behavior policy, '\n"
                "        f'so alpha_mu_next MUST remain 1.0 (when not has_beta), but got {_amu_next}! '\n"
                "        'Only update alpha_mu_next inside `if has_beta:` (`else: alpha_mu_next = float(alpha_mu)`).'\n"
                "    )\n"
                "print('SMOKE_MACRO_4ENV_OK', res['solver_backend'], f'D={ck[\"cbar\"].shape[0]}', round(res['curve'][-1]['w_norm'], 6))\n"
            )
        if (spec is not None and (spec.objective, spec.solver, spec.behavior) == ("J", "TD", "D")
                and (role == "micro" or spec.has_emphatic_trace)):
            test_code += inspect.getsource(_check_td_d_transition)
            test_code += f"\n_replay = _check_td_d_transition({'m' if role == 'micro' else 'd'}, {role!r})\n"
            test_code += "print('TD_D_BATCH_REPLAY_OK', _replay)\n"
            if role == "micro":
                root = Path(__file__).resolve().parents[2]
                test_code += inspect.getsource(_replay_td_d_cells)
                test_code += (
                    "\nimport yaml, sys\n"
                    f"sys.path.insert(0, {str(root / 'src')!r})\n"
                    "from templates.remote_grid_runner import expand_grid_cells\n"
                    f"with open({str(root / 'configs/deadly_triad_grid.yaml')!r}, encoding='utf-8') as f:\n"
                    "    _cells = expand_grid_cells(yaml.safe_load(f))[0]\n"
                    "assert len({c['cell_id'] for c in _cells}) == len(_cells) == 104\n"
                    "_tests = _replay_td_d_cells(m, _cells)\n"
                    "_errors = _tests['random_field_batches']\n"
                    "_peak = max(_errors, key=lambda r: max(r['max_abs_error'].values()))\n"
                    "print('TD_D_GRID_REPLAY_OK', len(_errors), 'peak', _peak, "
                    "'opposite_tail_batches', len(_tests['opposite_tail_batches']), "
                    "'faults', _tests['fault_injections'])\n"
                )
        bounded_env = build_bounded_thread_env(num_threads=threads)
        with validation_slot():
            proc = subprocess.run(
                [self.python_bin, "-W", "ignore", "-c", test_code],
                env=bounded_env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                # Full endpoint response and any refined quadrature are CPU intensive.
                timeout=21600 if (role == "macro" and expect_closed and spec.sampling == "M"
                                 and spec.behavior == "D" and spec.solver == "TD") else 900,
            )
        out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
        if proc.returncode != 0:
            tail = out[-2200:] if len(out) > 2200 else out
            return False, f"[{role}] 4-env FP64 smoke test failed:\n{tail}"
        return True, out

    def run_cross_module_consistency_gate(self, compute_dir: Path, spec: RLConfigSpec) -> Tuple[bool, str]:
        """
        Check timing, offsets, sector alignment and update identities on the CPU.
        Report the two empirical errors for E1, E2 and E3+ without grading their size.
        """
        is_ngq = (spec.dmft_route != "GAUSSIAN_10_STEP")
        r_gate = 4096 if is_ngq else 2048
        q_gate = 4096 if is_ngq else 512
        gam_g = 0.85 if is_ngq else 0.95
        dm_g = 0.15 if is_ngq else 0.25
        spi_g = 0.90 if is_ngq else 0.85
        ew_g = 0.15 if is_ngq else 0.18
        epi_g = 0.08 if is_ngq else 0.09
        threads = validation_threads(not is_ngq and spec.sampling == "M")
        gate_script = (
            "import sys, math, warnings, torch\n"
            f"torch.set_num_threads({threads})\n"
            "warnings.filterwarnings('ignore')\n"
            f"sys.path.insert(0, {str(compute_dir)!r})\n"
            "import micro_mc_impl as mic\n"
            "import macro_dmft_impl as mac\n"
            "S = 128\n"
            "def run_pair(env_nm, horizon=48, scale=1.0):\n"
            "    params = dict(\n"
            f"        env_name=env_nm, feat_kind='G', N_dim=64, R_traj={r_gate}, T_horizon=horizon,\n"
            f"        batch_B=8, gamma={gam_g}, delta_m={dm_g}, sigma_pi={spi_g}, sigma_mu=1.00,\n"
            f"        eta_w={ew_g}*scale, eta_pi={epi_g}*scale, eta_y=0.15*scale, eta_f=0.08*scale, device_str='cpu'\n"
            "    )\n"
            "    return (mic.run_micro_mc_condition(seed=202612, **params),\n"
            f"            mac.run_macro_dmft_condition(Q_particles={q_gate}, seed=702612, **params))\n"
            "def eval_pair(env_nm):\n"
            "    r_mic, r_mac = run_pair(env_nm)\n"
            # The deterministic offset is outside the state charges. With theta_0 = 0,
            # beta_1 = 0.9 beta_0, with no random component or cross-covariance.
            f"    if {spec.behavior in ('T', 'D')!r}:\n"
            "        for side, result in (('micro', r_mic), ('macro', r_mac)):\n"
            "            first = result['checkpoints'][1]\n"
            "            offset = S * first['sector_names'].index('theta_mu')\n"
            "            beta = slice(offset, offset + S)\n"
            "            mean_err = first['cbar'][beta].abs().max().item()\n"
            "            cov_err = first['Vc'][beta, :].abs().max().item()\n"
            f"            norm_err = abs(result['curve'][1]['mu_norm'] - 0.9 * {dm_g})\n"
            "            assert mean_err < 1e-12 and cov_err < 1e-12 and norm_err < 1e-12, (\n"
            "                f'{env_nm} {side}: Behavior {mic.BEHAVIOR_MODE} must track the pre-update actor. '\n"
            "                f'First-step beta errors: charge={mean_err:.3e}, covariance={cov_err:.3e}, norm={norm_err:.3e}'\n"
            "            )\n"
            f"            if {spec.behavior == 'D'!r}:\n"
            f"                pi, mu = 0.0, {dm_g}\n"
            "                for n in range(1, 7):\n"
            f"                    pi, mu = pi + 0.05 * {epi_g} * (mu - pi), 0.9 * mu + 0.1 * pi\n"
            "                    ck = result['checkpoints'].get(n)\n"
            "                    if ck is not None:\n"
            f"                        assert abs(ck['alpha_pi_e0'] - pi) < 1e-12 and abs(ck['alpha_mu'] * {dm_g} - mu) < 1e-12, (\n"
            "                            f'{env_nm} {side}: D intercepts must use the pre-update actor and behavior at step {n}'\n"
            "                        )\n"
            # At zero initial charges the D pull acts only on the intercept. Halve
            # all fresh increments together to preserve NGQ relative tail weights.
            f"    if {spec.behavior == 'D'!r} and env_nm == 'E1':\n"
            "        half = run_pair(env_nm, horizon=8, scale=0.5)\n"
            "        for side, full, reduced in zip(('micro', 'macro'), (r_mic, r_mac), half):\n"
            "            a, b = full['checkpoints'][1], reduced['checkpoints'][1]\n"
            "            actor = slice(S, 2*S)\n"
            "            assert a['Vc'][actor, actor].diagonal().sum() > 0, f'{side}: missing D actor innovation'\n"
            "            torch.testing.assert_close(a['cbar'][actor], 2 * b['cbar'][actor], rtol=1e-9, atol=1e-12,\n"
            "                                       msg=f'{side}: D pull must not attenuate the fresh actor increment')\n"
            "            torch.testing.assert_close(a['Vc'][actor], 4 * b['Vc'][actor], rtol=1e-9, atol=1e-12,\n"
            "                                       msg=f'{side}: D pull must not attenuate the fresh actor covariance')\n"
            "    n_last = max(r_mic['checkpoints'].keys())\n"
            "    assert n_last == max(r_mac['checkpoints']) == 6, 'Incomplete six-update comparison'\n"
            "    ck_mic, ck_mac = r_mic['checkpoints'][n_last], r_mac['checkpoints'][n_last]\n"
            "    roles = ck_mic['sector_gram_roles']\n"
            "    assert roles == ck_mac['sector_gram_roles'] and ck_mic['sector_names'] == ck_mac['sector_names']\n"
            "    for ck in (ck_mic, ck_mac):\n"
            "        assert torch.isfinite(ck['cbar']).all() and torch.isfinite(ck['Vc']).all()\n"
            "    Kp, Ks = r_mic['K_phi'], r_mic['K_psi']\n"
            "    grams = [Kp if r == 'phi' else Ks for r in roles]\n"
            "    dc = ck_mac['cbar'] - ck_mic['cbar']\n"
            "    num_d = sum(float((dc[i*S:(i+1)*S] @ grams[i] @ dc[i*S:(i+1)*S]).item()) for i in range(len(grams)))\n"
            "    den_d = sum(float((ck_mic['cbar'][i*S:(i+1)*S] @ grams[i] @ ck_mic['cbar'][i*S:(i+1)*S]).item()) for i in range(len(grams)))\n"
            "    dyn_err = 100.0 * math.sqrt(max(0.0, num_d)) / math.sqrt(max(den_d, 1e-30))\n"
            "    def frob2(A):\n"
            "        tot = 0.0\n"
            "        for i in range(len(grams)):\n"
            "            for j in range(len(grams)):\n"
            "                blk = A[i*S:(i+1)*S, j*S:(j+1)*S]\n"
            "                tot += float(torch.sum((grams[i] @ blk) * (blk @ grams[j])).item())\n"
            "        return max(0.0, tot)\n"
            "    noi_err = 100.0 * math.sqrt(frob2(ck_mac['Vc'] - ck_mic['Vc'])) / math.sqrt(max(frob2(ck_mic['Vc']), 1e-30))\n"
            "    return dyn_err, noi_err, r_mac['solver_backend']\n"
            "d1, n1, b1 = eval_pair('E1')\n"
            "d2, n2, b2 = eval_pair('E2')\n"
            "d3, n3, b3 = eval_pair('E3+')\n"
            "print(f'PRE_SSH_CONSISTENCY E1(dyn={d1:.2f}%,noise={n1:.2f}%) E2(dyn={d2:.2f}%,noise={n2:.2f}%) E3+(dyn={d3:.2f}%,noise={n3:.2f}%) backend={b2}')\n"
            "assert all(math.isfinite(x) for x in (d1, d2, d3, n1, n2, n3)), 'Nonfinite CPU comparison'\n"
        )
        bounded_env = build_bounded_thread_env(num_threads=threads)
        with validation_slot():
            proc = subprocess.run(
                [self.python_bin, "-W", "ignore", "-c", gate_script],
                env=bounded_env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=28800 if (not is_ngq and spec.sampling == "M"
                                 and spec.behavior == "D" and spec.solver == "TD") else 900,
            )
        out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
        if proc.returncode != 0:
            tail = out[-2200:] if len(out) > 2200 else out
            return False, f"[{spec.config_id}] Pre-SSH Micro-vs-Macro Consistency Gate REJECTED:\n{tail}"
        return True, out.splitlines()[-1]
