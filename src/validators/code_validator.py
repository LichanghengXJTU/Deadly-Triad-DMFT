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
import subprocess
from pathlib import Path
from typing import Optional, Set, Tuple

from core.concurrency_guard import build_bounded_thread_env, local_cpu_slot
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

            methods = {n.name: n for n in cls_node.body if isinstance(n, ast.FunctionDef)}
            has_runtime_base = any(
                (isinstance(b, ast.Name) and b.id == "_LockedGaussianRuntimeBase") for b in cls_node.bases
            )
            req_methods = ("total_moments", "step") if has_runtime_base else ("__init__", "total_moments", "step", "predict_observables")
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
            if "project_psd_sym_torch" not in class_calls:
                return (
                    False,
                    "[MacroSemantic] `ClosedGaussianMacroDMFT.total_moments()` must project total covariance onto the symmetric PSD cone via `project_psd_sym_torch(...)`!",
                )
            return True, "[MacroSemantic] Deterministic ClosedGaussianMacroDMFT & multi-sector bridge AST verified."

        fn_names = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
        for req_fn in ("_cramer_quenched_functional_moments", "_ngq_functional_pushforward_step"):
            if req_fn not in fn_names:
                return False, f"[MacroSemantic] `NGQ_11_STEP` slot must define `{req_fn}`!"
        if "RESET" not in slot_code and '"reset"' not in slot_code and "'reset'" not in slot_code:
            return False, "[MacroSemantic] `_ngq_functional_pushforward_step` must use `env_gpu['reset']` (`0.005`), never hardcoded `0.05`!"
        return True, "[MacroSemantic] Non-Gaussian Quenched Cramér functional operator AST verified."

    def run_local_smoke_test(self, compute_dir: Path, role: str, spec: Optional[RLConfigSpec] = None) -> Tuple[bool, str]:
        """
        Runs a 4-environment (`E1, E2, E3+, E3-`) PyTorch FP64 smoke test verifying
        multi-sector checkpoint dimensions, matrix symmetry, PSD eigenvalues, and backend routing.
        """
        n_mov = 2
        if spec is not None:
            n_mov = 2 + (1 if spec.has_tracked_beta else 0) + (1 if spec.has_aux_y else 0) + (1 if spec.has_learned_eta else 0)
        expect_closed = (spec is not None and spec.dmft_route == "GAUSSIAN_10_STEP")

        if role == "micro":
            test_code = (
                "import sys, math, warnings, torch\n"
                "torch.set_num_threads(4)\n"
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
                "print('SMOKE_MICRO_4ENV_OK', f'D={ck[\"cbar\"].shape[0]}', round(res['curve'][-1]['w_norm'], 6), round(res['curve'][-1]['theta_norm'], 6))\n"
            )
        else:
            test_code = (
                "import sys, math, warnings, torch\n"
                "torch.set_num_threads(4)\n"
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
                f"if {expect_closed!r}:\n"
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
                "print('SMOKE_MACRO_4ENV_OK', res['solver_backend'], f'D={ck[\"cbar\"].shape[0]}', round(res['curve'][-1]['w_norm'], 6))\n"
            )
        bounded_env = build_bounded_thread_env(num_threads=4)
        with local_cpu_slot():
            proc = subprocess.run(
                [self.python_bin, "-W", "ignore", "-c", test_code],
                env=bounded_env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=120,
            )
        out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
        if proc.returncode != 0:
            tail = out[-2200:] if len(out) > 2200 else out
            return False, f"[{role}] 4-env FP64 smoke test failed:\n{tail}"
        return True, out

    def run_cross_module_consistency_gate(self, compute_dir: Path, spec: RLConfigSpec) -> Tuple[bool, str]:
        """
        Pre-SSH Cross-Module Micro-vs-Macro Statistical Consistency Gatekeeper.
        Executes `micro_mc_impl` vs `macro_dmft_impl` locally on CPU across `E1`, `E2`, and `E3+`
        over 6 full Markov bridge steps (`T_horizon=48, batch_B=8`) at a verified `C_4`-subcritical
        Global-`C_2` anchor (so finite-sample 4th-moment covariance estimators converge cleanly on CPU)
        and verifies full multi-sector Gram-parameter Dynamics L2 < 10% and Noise Frob < 18%.
        """
        is_ngq = (spec.dmft_route != "GAUSSIAN_10_STEP")
        r_gate = 4096 if is_ngq else 2048
        q_gate = 4096 if is_ngq else 512
        gam_g = 0.85 if is_ngq else 0.95
        dm_g = 0.15 if is_ngq else 0.25
        spi_g = 0.90 if is_ngq else 0.85
        ew_g = 0.15 if is_ngq else 0.18
        epi_g = 0.08 if is_ngq else 0.09
        gate_script = (
            "import sys, math, warnings, torch\n"
            "torch.set_num_threads(4)\n"
            "warnings.filterwarnings('ignore')\n"
            f"sys.path.insert(0, {str(compute_dir)!r})\n"
            "import micro_mc_impl as mic\n"
            "import macro_dmft_impl as mac\n"
            "S = 128\n"
            "def eval_pair(env_nm):\n"
            "    r_mic = mic.run_micro_mc_condition(\n"
            f"        env_name=env_nm, feat_kind='G', N_dim=64, R_traj={r_gate}, T_horizon=48,\n"
            f"        batch_B=8, gamma={gam_g}, delta_m={dm_g}, sigma_pi={spi_g}, sigma_mu=1.00,\n"
            f"        eta_w={ew_g}, eta_pi={epi_g}, eta_y=0.15, eta_f=0.08, seed=202612, device_str='cpu'\n"
            "    )\n"
            "    r_mac = mac.run_macro_dmft_condition(\n"
            f"        env_name=env_nm, feat_kind='G', N_dim=64, R_traj={r_gate}, T_horizon=48,\n"
            f"        batch_B=8, gamma={gam_g}, delta_m={dm_g}, sigma_pi={spi_g}, sigma_mu=1.00,\n"
            f"        eta_w={ew_g}, eta_pi={epi_g}, eta_y=0.15, eta_f=0.08, Q_particles={q_gate}, seed=702612, device_str='cpu'\n"
            "    )\n"
            "    n_last = max(r_mic['checkpoints'].keys())\n"
            "    ck_mic, ck_mac = r_mic['checkpoints'][n_last], r_mac['checkpoints'][n_last]\n"
            "    roles = ck_mic['sector_gram_roles']\n"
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
            "assert d1 < 10.0 and d2 < 10.0 and d3 < 10.0, f'Pre-SSH Dynamics L2 mismatch too large: E1={d1:.2f}%, E2={d2:.2f}%, E3+={d3:.2f}%'\n"
            "assert n1 < 18.0 and n2 < 18.0 and n3 < 18.0, f'Pre-SSH Noise Matrix Frob mismatch too large: E1={n1:.2f}%, E2={n2:.2f}%, E3+={n3:.2f}%'\n"
        )
        bounded_env = build_bounded_thread_env(num_threads=4)
        with local_cpu_slot():
            proc = subprocess.run(
                [self.python_bin, "-W", "ignore", "-c", gate_script],
                env=bounded_env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=150,
            )
        out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
        if proc.returncode != 0:
            tail = out[-2200:] if len(out) > 2200 else out
            return False, f"[{spec.config_id}] Pre-SSH Micro-vs-Macro Consistency Gate REJECTED:\n{tail}"
        return True, out.splitlines()[-1]
