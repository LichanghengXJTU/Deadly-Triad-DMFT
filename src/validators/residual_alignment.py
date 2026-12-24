"""Exact reordering of the sampled Gaussian target residual for behavior D."""

from __future__ import annotations

import ast
from collections import Counter

from core.config_catalog import RLConfigSpec


def stabilize_d_residual(slot_code: str, spec: RLConfigSpec) -> str:
    """Preserve the environment action and noise draw in a generated batch loop.

    Recognize the direct local assignments used by the runtime contract. Leave
    different expressions to the independent numerical transition test. AST byte
    offsets keep the rest of the submitted source, including comments, intact.
    """
    if spec.behavior != "D":
        return slot_code
    try:
        tree = ast.parse(slot_code)
    except SyntaxError:
        return slot_code  # the regular validator reports the original syntax error
    targets = {"microscopic_batch_step_gpu", "_ngq_functional_pushforward_step"}
    functions = [fn for fn in tree.body if isinstance(fn, ast.FunctionDef) and fn.name in targets]
    if len(functions) != 1:
        return slot_code
    fn = functions[0]
    writes = Counter(n.id for n in ast.walk(fn)
                     if isinstance(n, ast.Name) and not isinstance(n.ctx, ast.Load))
    if writes["sigma_mu"]:
        return slot_code
    aliases = {"sigma_mu"}
    direct = {ast.dump(ast.parse(expr, mode="eval").body)
              for expr in ("sigma_mu", "float(sigma_mu)")}
    residual = ast.dump(ast.parse("a - m_pi_s", mode="eval").body)
    edits = []
    for loop in fn.body:
        if (isinstance(loop, ast.Assign) and len(loop.targets) == 1
                and isinstance(loop.targets[0], ast.Name) and writes[loop.targets[0].id] == 1
                and ast.dump(loop.value) in direct and not writes["float"]):
            aliases.add(loop.targets[0].id)
        if not isinstance(loop, ast.For):
            continue
        names = {"a", "m_pi_s", "m_mu_s", "xi"} | aliases
        draws = {ast.dump(ast.parse(f"m_mu_s + {name} * xi", mode="eval").body): name
                 for name in aliases}
        hits = [j for j, stmt in enumerate(loop.body)
                if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name) and stmt.targets[0].id == "a"
                and ast.dump(stmt.value) in draws]
        if len(hits) != 1:
            continue
        scale = draws[ast.dump(loop.body[hits[0]].value)]
        for stmt in loop.body[hits[0] + 1:]:
            if isinstance(stmt, ast.FunctionDef) and stmt.name not in names and not stmt.decorator_list:
                continue
            nodes = list(ast.walk(stmt))
            if any(isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.Lambda, ast.For, ast.While))
                   or (isinstance(n, ast.Name) and n.id in names and not isinstance(n.ctx, ast.Load))
                   or (isinstance(n, ast.Attribute) and n.attr.endswith("_")
                       and isinstance(n.value, ast.Name) and n.value.id in names)
                   for n in nodes):
                break
            edits.extend((n, scale) for n in nodes if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Sub)
                         and ast.dump(n) == residual and n.lineno == n.end_lineno)
    if not edits:
        return slot_code
    lines = slot_code.encode("utf-8").splitlines(keepends=True)
    for node, scale in sorted(edits, key=lambda pair: (pair[0].lineno, pair[0].col_offset), reverse=True):
        line = lines[node.lineno - 1]
        replacement = f"((m_mu_s - m_pi_s) + {scale} * xi)".encode("utf-8")
        lines[node.lineno - 1] = (
            line[:node.col_offset] + replacement + line[node.end_col_offset:]
        )
    return b"".join(lines).decode("utf-8")
