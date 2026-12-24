r"""
Two Strictly Isolated Compute Code Agents (`Agent_Code_MicroMC` ⊥ `Agent_Code_MacroDMFT`)
with isolated code synthesis and pre-SSH cross-module validation.

  1. `run_isolated_micro_mc_code_agent(...)`:
     Synthesizes `microscopic_batch_step_gpu` in `micro_mc_impl.py` directly from ONLY the
     Stage-1 certified Microscopic RL Equation System (`M1..M_K`) and the MDP transition
     contract (`model.cuh` / `env_gpu` schema). Local synthesis can begin after Stage 1. Remote simulation waits for review.
  2. `run_isolated_macro_dmft_code_agent(...)`:
     Synthesizes `ClosedGaussianMacroDMFT(_LockedGaussianRuntimeBase)` (for `GAUSSIAN_10_STEP`)
     or `_ngq_functional_pushforward_step` (for
     `NGQ_11_STEP`) in `macro_dmft_impl.py` directly from the Stage-2 derived Macroscopic
     Dynamical & Noise Evolution Matrix Equations.
  3. `verify_pre_ssh_cross_module_gate(...)`:
     Verifies `E1` & `E2` micro-vs-macro statistical agreement before remote `macro-and-merge`.

Neither agent receives pre-written slot implementation code (`fallback_builder=None`), and
neither agent ever sees the other agent's source code (`shared_history_messages == 0`).
"""
from __future__ import annotations

import hashlib
import re
import shutil
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from core.config_catalog import RLConfigSpec
from core.stateless_agent import StatelessAgentEngine
from validators.code_validator import ComputeCodeValidator
from validators.residual_alignment import stabilize_d_residual
from validators.trace_observation import normalize_trace_observation


SYSTEM_PROMPT_MICRO_CODE = r"""You are Agent_Code_MicroMC, an isolated scientific computing agent in a tightly constrained DMFT workflow.
You have ZERO shared memory with any other agent and ZERO access to the macroscopic DMFT solver.
Your task is to synthesize the exact Python implementation of `def microscopic_batch_step_gpu(...)` for `micro_mc_impl.py` directly from:
  1. The Stage-1 Certified Microscopic RL Equations (`certified_stage1_microscopic_equations`), and
  2. The `runtime_mdp_and_api_contract` specifying the exact MDP transition physics (`E1` vs `E2/E3+/E3-`), `env_gpu` tensor keys, and function signature.

Output strict JSON ONLY (keep `verified_equation_mapping` values concise — 1 short phrase each — so token budget goes to exact code):
{
  "config_id": "Vxxxx",
  "verified_equation_mapping": {"M1": "...", "M2": "..."},
  "slot_code": "def microscopic_batch_step_gpu(\n    *,\n    env_idx: int,\n    ...\n):\n    ..."
}

HARD GATEKEEPER CONSTRAINTS:
1. Pure PyTorch (`torch.float64`) ONLY — ZERO `numpy`, ZERO OS/network imports, ZERO import of `macro_dmft_impl`.
2. Match the EXACT keyword-only signature and 7-element return tuple `(dC_w, dC_pi, dC_mu, dC_y, dC_eta, s_work, F_work)` specified in `runtime_mdp_and_api_contract`.
3. Non-E1 (`env_idx != 0`) state reset probability MUST read `reset_prob = float(env_gpu["reset"])` (which equals `RESET = 0.005` from `model.cuh`). NEVER hardcode `0.05`!
4. DYNAMIC BEHAVIOR STATIONARY LAW & EXACT OCCUPANCY (`train_kernels.cu:161-168`): At the start of every outer batch step (BEFORE `SAMPLING_MODE == "T"` reset and BEFORE the `for _b in range(batch_B):` loop), call `q_cur, q_cdf_cur, interest_cur = batched_behavior_laws_gpu(env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu)`. Use `sample_iid_states_gpu(q_cdf_cur, u_s)` for `SAMPLING_MODE == "I"`, use `gather_state_vec_gpu(interest_cur, s_idx)` whenever reading state interest (`SAMPLING_MODE == "T"` trace reset, `trace` update, and `learned` `eta` update), and whenever `"exact"` is in `(KC_MODE, KA_MODE)`, call `Fexact_cur = batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi, Mmu_cur=Mmu_cur, q_override=q_cur)` so `(q_{\mu_n}, q_cdf_n, i_n, f_n^*)` all update dynamically with the current policy!
5. Accumulate batch state-charge increments via `.scatter_add_(1, ...)` for every active movable sector (`dC_w` on `s_b` [and `sp_b` for G2/TC], `dC_pi` on `s_b` with exact `1.0 / (sigma_pi * sigma_pi)` score factor, `dC_y` on `s_b` if `SOLVER_MODE in ("G2", "TC")`, and `dC_eta` on successor state `sp_b` if `"learned" in (KC_MODE, KA_MODE)`). CRITICAL: `Feta_cur` passed into `microscopic_batch_step_gpu` ALREADY equals `f_{\eta,n}(s) = 1.0 + (C_\eta @ K_\psi)_s` (the `1.0` offset is ALREADY included by the outer loop!). Therefore, `kc_val`/`ka_val` for `("unit","fixed","exact","trace","learned")` MUST be `1.0`, `env_gpu["fixed_mult"][s_b]`, `Fexact_cur.gather(1, s_b.unsqueeze(1)).squeeze(1)`, `F_work`, and `Feta_cur.gather(1, s_b.unsqueeze(1)).squeeze(1)` respectively — NEVER write `1.0 + Feta_cur.gather(...)`! Leave `dC_mu` as zeros `(R_cnt, S)`.
"""


SYSTEM_PROMPT_MACRO_GAUSSIAN_CODE = r"""You are Agent_Code_MacroDMFT, an isolated scientific computing agent in a tightly constrained DMFT workflow.
You have ZERO shared memory with any other agent and ZERO access to the microscopic Monte Carlo code.
Your task is to synthesize `class ClosedGaussianMacroDMFT(_LockedGaussianRuntimeBase):` for `macro_dmft_impl.py`, implementing the Stage-2 derived **Macroscopic Dynamical Evolution Equation** and **Macroscopic Noise Evolution Matrix Equation** (`total_moments` and `step`) in pure PyTorch FP64 over the typed runtime base class `_LockedGaussianRuntimeBase` and kernel operators documented in `macro_runtime_api_contract`.

Output strict JSON ONLY (keep the two summary strings concise — 1-2 sentences each — so your token budget goes to clean, exact code):
{
  "config_id": "Vxxxx",
  "macro_dynamical_eq_summary": "<1-2 sentence summary>",
  "macro_noise_matrix_eq_summary": "<1-2 sentence summary>",
  "slot_code": "class ClosedGaussianMacroDMFT(_LockedGaussianRuntimeBase):\n    ..."
}

HARD GATEKEEPER CONSTRAINTS:
1. Pure PyTorch (`torch.float64`) ONLY — ZERO `numpy`, ZERO OS/network imports, ZERO import of `micro_mc_impl`.
2. Subclass `_LockedGaussianRuntimeBase` (`class ClosedGaussianMacroDMFT(_LockedGaussianRuntimeBase):`) — do NOT rewrite `__init__` or `predict_observables`; implement `@torch.no_grad() def total_moments(self) -> Tuple[torch.Tensor, torch.Tensor]:` and `@torch.no_grad() def step(self) -> bool:` (plus any deterministic private helper methods if desired).
3. `ClosedGaussianMacroDMFT` MUST be a genuine deterministic closed-form / quadrature DMFT solver — NEVER call `torch.rand`, `torch.randn`, `torch.randint`, or `_ngq_functional_pushforward_step` anywhere in the class!
4. NEVER write bare `except:` or `except Exception:` (which silently masks tensor/keyword bugs and triggers wrong pole fallback)! Only catch `FloatingPointError` around numerical eigendecomposition/bridge calls.
5. Track ALL active movable parameter sectors (`self.D = len(self.sec_names) * S`), pass exact keyword arguments to `propagate_markov_bridge_runtime` / `propagate_iid_gaussian_runtime` / `single_step_excess_radial_var_runtime` matching `macro_runtime_api_contract`, and project total covariance onto the symmetric PSD cone via `project_psd_sym_torch(...)` in `total_moments(self)`.
6. CRITICAL TWO-PHASE LAW OF TOTAL COVARIANCE ORDERING IN `total_moments(self)` AND EXIT-MOMENT CONSERVATION IN `step(self)`:
   - In `total_moments(self)`: When `self.use_two_phase` is `True`, compute the COMBINED global mean `cbar` FIRST across BOTH phase-0 and phase-1 (`cbar = self.p0_vec @ self.mu0_mat + self.p1_vec @ self.mu1_mat` for Markov; `cbar = self.p0_sc * self.mu0_vec + self.p1_sc * self.mu1_vec` for i.i.d.), and ONLY THEN compute deviations `d0 = mu0 - cbar` and `d1 = mu1 - cbar` around that combined `cbar`!
   - In `step(self)` for i.i.d. two-phase (`not self.is_markov and self.use_two_phase`): `propagate_iid_gaussian_runtime` returns CONDITIONAL moments `(mu_0_all, W_0_all)` and `(mu_00, W_00)`. You MUST weight them by exact probabilities `p_00_s = self.p0_sc * self.alpha0` and `p_01_s = self.p0_sc * (1.0 - self.alpha0)`:
     `M1_0_all_v = self.p0_sc * mu_0_all`, `M2_0_all_m = self.p0_sc * (W_0_all + torch.outer(mu_0_all, mu_0_all))`,
     `M1_00_v = p_00_s * mu_00`, `M2_00_m = p_00_s * (W_00 + torch.outer(mu_00, mu_00))`,
     `M1_01_v = M1_0_all_v - M1_00_v`, `M2_01_m = M2_0_all_m - M2_00_m`,
     `p1_next = self.p1_sc + p_01_s`, `mu1_next = (M1_11_v + M1_01_v) / max(p1_next, 1e-30)`,
     `W1_next = project_psd_sym_torch((M2_11_m + M2_01_m) / max(p1_next, 1e-30) - torch.outer(mu1_next, mu1_next))`!
     NEVER omit the `p0_sc` / `p1_next` (`1 - alpha0`) probability normalization!
   - Call `self.refresh_dynamic_behavior_kernel()` at the start of `step(self)` so `P_{\mu_n}` and `q_{\mu_n}` stay synchronized at every outer step.
"""


SYSTEM_PROMPT_MACRO_NGQ_CODE = r"""You are Agent_Code_MacroDMFT, an isolated scientific computing agent in a tightly constrained DMFT workflow.
You have ZERO shared memory with any other agent and ZERO access to the microscopic Monte Carlo code.
The locked runtime computes the Step 11 weighted moments. Synthesize only `def _ngq_functional_pushforward_step(...)` for `macro_dmft_impl.py` implementing the Stage-2 derived 11-step Non-Gaussian Single-Site Functional Measure Pushforward & Cramér Quenched Noise Matrix Evolution in pure PyTorch FP64.

Output strict JSON ONLY (keep summary strings concise — 1-2 sentences each):
{
  "config_id": "Vxxxx",
  "macro_dynamical_eq_summary": "<1-2 sentence summary>",
  "macro_noise_matrix_eq_summary": "<1-2 sentence summary>",
  "slot_code": "@torch.no_grad()\ndef _ngq_functional_pushforward_step(...):\n    ..."
}

HARD GATEKEEPER CONSTRAINTS:
1. Pure PyTorch (`torch.float64`) ONLY — ZERO `numpy`, ZERO OS/network imports, ZERO import of `micro_mc_impl`.
2. Preserve exact function signatures & return tuples in `macro_runtime_api_contract`, use `reset_prob = float(env_gpu["reset"])` (`0.005`, NEVER `0.05`), call `q_cur, q_cdf_cur, interest_cur = batched_behavior_laws_gpu(env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu)` at the start of `_ngq_functional_pushforward_step` (using `sample_iid_states_gpu(q_cdf_cur, u_s)` for `SAMPLING_MODE == "I"`, `gather_state_vec_gpu(interest_cur, ...)` for all interest lookups, and `batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi, M_mu=Mmu_cur, q_override=q_cur)` when `"exact"` is active), define `Feta_field = 1.0 + ceta @ K_psi` when `"learned"` is active (using `Feta_field.gather(...)` directly for `"learned"` without adding `1.0` a second time!), and evolve all active movable sectors from `active_movable_sectors()` plus the emphatic trace column `F_work`.
3. CRITICAL `SAMPLING_MODE == "T"` OUTER-BATCH RESET IN `_ngq_functional_pushforward_step`: When `SAMPLING_MODE == "T"`, at the START of `_ngq_functional_pushforward_step` (BEFORE the `for _ in range(batch_B):` loop), every particle begins a fresh ordered rollout segment — you MUST draw `s_work = torch.randint(0, S, (Q,), dtype=torch.int64, device=device, generator=gen)` AND reset `F_work = gather_state_vec_gpu(interest_cur, s_work).clone()` (when `has_trace` is `True`). NEVER initialize `s_work = s_q` or carry `F_work = z_q[:, -1].clone()` across outer batches when `SAMPLING_MODE == "T"`! Only use `s_work = s_q.clone()` and `F_work = z_q[:, -1].clone()` when `SAMPLING_MODE != "T"`.
4. CRITICAL FROZEN BEHAVIOR POLICY INVARIANT (`BEHAVIOR_MODE in ("A", "B")`): In `_ngq_functional_pushforward_step`, ONLY update `cmu_next` and `alpha_mu_next` via `eta_mu_track` when `has_beta` is `True` (`BEHAVIOR_MODE in ("T", "D")`). When `not has_beta` (`BEHAVIOR_MODE in ("A", "B")`), the behavior policy is frozen (`m_\mu(s) = \delta_m`), so `alpha_mu_next` MUST remain `float(alpha_mu)` (`1.0`) — NEVER decay `alpha_mu_next` with `(1.0 - eta_mu_track) * alpha_mu` when `not has_beta`!
"""


def _bind_skeleton_constants(template_src: str, spec: RLConfigSpec) -> str:
    reps = {
        "__CONFIG_ID__": spec.config_id,
        "__DMFT_ROUTE__": spec.dmft_route,
        "__OBJECTIVE__": spec.objective,
        "__SOLVER__": spec.solver,
        "__BEHAVIOR__": spec.behavior,
        "__SAMPLING__": spec.sampling,
        "__KC__": spec.kc,
        "__KA__": spec.ka,
    }
    out = template_src
    for k, v in reps.items():
        out = out.replace(k, v)
    # Keep the quenched particle integrator's FP64 safeguards local to NGQ.
    if spec.dmft_route != "NGQ_11_STEP":
        out = re.sub(
            r"(?ms)^ *# BEGIN_NGQ_SCALED_NORMS\n.*?^ *# END_NGQ_SCALED_NORMS\n",
            "", out,
        )
    # Continuing TD/D Gaussian integration is not part of an IID, reset, or
    # NGQ solver. Keep the dedicated implementation out of their review packets.
    if not (spec.objective == "J" and spec.behavior == "D" and spec.solver == "TD"
            and spec.sampling == "M" and spec.dmft_route == "GAUSSIAN_10_STEP"):
        out = re.sub(
            r"(?ms)^# BEGIN_TRACKED_MARKOV_HELPERS\n.*?^# END_TRACKED_MARKOV_HELPERS\n",
            "_tracked_markov_response = _tracked_single_edge = _advance_tracked_markov = None\n",
            out,
        )
        out = re.sub(
            r"(?ms)^ *# BEGIN_TRACKED_MERGE_POLE\n.*?^ *# END_TRACKED_MERGE_POLE\n",
            "", out,
        )
    if not (spec.objective == "J" and spec.behavior == "D" and spec.solver == "TD"
            and spec.sampling == "T" and spec.dmft_route == "GAUSSIAN_10_STEP"):
        out = re.sub(
            r"(?ms)^ *# BEGIN_TRACKED_ROLLOUT_OBSERVATION\n.*?^ *# END_TRACKED_ROLLOUT_OBSERVATION\n",
            "", out,
        )
    return out


def _inject_slot(bound_src: str, begin_marker: str, end_marker: str, new_slot: str) -> str:
    if begin_marker not in bound_src or end_marker not in bound_src:
        raise RuntimeError(f"Slot markers `{begin_marker}` .. `{end_marker}` not found in skeleton!")
    pattern = rf"{re.escape(begin_marker)}\n.*?\n{re.escape(end_marker)}"
    replacement = f"{begin_marker}\n{new_slot.strip()}\n{end_marker}"
    return re.sub(pattern, lambda _m: replacement, bound_src, count=1, flags=re.S)


def _build_micro_runtime_contract(spec: RLConfigSpec) -> Dict[str, Any]:
    action_rule = (
        "4) Draw u_mix after u2. For behavior B choose a=m_pi_s+sigma_pi*xi when u_mix>=0.25, "
        "else a=m_mu_s+sigma_mu*xi. Use rho=p_pi/(0.75*p_pi+0.25*p_mu0) with both normalized "
        "Gaussian densities, including their 1/sigma prefactors. Set u_pi=a-m_pi_s for the score. The resulting bound is 4/3.\n"
        if spec.behavior == "B" else
        "4) Draw a=m_mu_s+sigma_mu*xi. Keep the Gaussian innovation when computing "
        "u_pi=(m_mu_s-m_pi_s)+sigma_mu*xi and use it in both ratio and score. Compute rho=exp(log(sigma_mu/sigma_pi) "
        "+ 0.5*(xi^2 - u_pi^2/sigma_pi^2)). Never clip the ratio or log-ratio.\n"
    )
    return {
        "module_globals_available": {
            "S": 128,
            "RESET": 0.005,
            "OBJECTIVE_MODE": spec.objective,
            "SOLVER_MODE": spec.solver,
            "BEHAVIOR_MODE": spec.behavior,
            "SAMPLING_MODE": spec.sampling,
            "KC_MODE": spec.kc,
            "KA_MODE": spec.ka,
            "batched_behavior_laws_gpu": "batched_behavior_laws_gpu(env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu) -> Tuple[q_cur, q_cdf_cur, interest_cur]",
            "sample_iid_states_gpu": "sample_iid_states_gpu(q_cdf_cur, u_s) -> torch.Tensor of shape (R_cnt,) int64",
            "gather_state_vec_gpu": "gather_state_vec_gpu(interest_cur, s_idx) -> torch.Tensor of shape (R_cnt,) float64",
            "batched_exact_occupancy_gpu": "batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi, Mmu_cur=Mmu_cur, q_override=q_cur) -> torch.Tensor of shape (R_cnt, S)",
        },
        "required_function_signature": (
            "def microscopic_batch_step_gpu(*, env_idx: int, env_gpu: Dict[str, Any], "
            "s_cur: torch.Tensor, F_cur: torch.Tensor, V_cur: torch.Tensor, Mpi_cur: torch.Tensor, Mmu_cur: torch.Tensor, "
            "Y_field_cur: Optional[torch.Tensor], Feta_cur: Optional[torch.Tensor], "
            "gamma: float, sigma_pi: float, sigma_mu: float, batch_B: int, "
            "eta_w: float, eta_pi: float, eta_y: float, eta_f: float, eta_mu_track: float, gen: torch.Generator) "
            "-> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, Optional[torch.Tensor], Optional[torch.Tensor], torch.Tensor, torch.Tensor]"
        ),
        "feta_cur_invariant": (
            "CRITICAL: `Feta_cur` passed into `microscopic_batch_step_gpu` ALREADY equals `1.0 + C_eta @ K_psi`! "
            "When `KC_MODE == 'learned'` or `KA_MODE == 'learned'`, gather `Feta_cur.gather(1, s_b.unsqueeze(1)).squeeze(1)` "
            "DIRECTLY — NEVER add `1.0 +` to `Feta_cur`!"
        ),
        "return_tuple_contract": (
            "(dC_w, dC_pi, dC_mu, dC_y, dC_eta, s_work, F_work) where dC_w, dC_pi, dC_mu have shape (R_cnt, S) float64. "
            "dC_pi contains only the batch score increment. Leave dC_mu zero. The outer loop applies "
            "Behavior D actor pull and T/D behavior tracking once using the pre-batch policies. "
            "dC_y is (R_cnt, S) if SOLVER_MODE in ('G2', 'TC') else None; "
            "dC_eta is (R_cnt, S) if 'learned' in (KC_MODE, KA_MODE) else None; "
            "s_work is int64 (R_cnt,); F_work is float64 (R_cnt,)."
        ),
        "env_gpu_dictionary_keys": {
            "reset": "float (0.005) — MUST read `reset_prob = float(env_gpu['reset'])`",
            "states": "(S,) float64 state coordinates x_s in [-1, 1]",
            "direction": "(S,) float64 (+1/-1)",
            "bias": "(S,) float64",
            "speed": "(S,) float64",
            "rewards": "(S,) float64 state rewards for env_idx in (1, 2, 3)",
            "q_cdf": "(S,) float64 cumulative stationary behavior distribution for SAMPLING_MODE == 'I'",
            "interest": "(S,) float64 state interest i(s)",
            "fixed_mult": "(S,) float64 frozen multiplier k_0(s) = 1 + 0.5*x_s",
        },
        "mdp_transition_and_sampling_physics": {
            "outer_batch_init": (
                "First call `q_cur, q_cdf_cur, interest_cur = batched_behavior_laws_gpu(env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu)`. "
                "If `'exact' in (KC_MODE, KA_MODE)`, call `Fexact_cur = batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi, Mmu_cur=Mmu_cur, q_override=q_cur)` else `None`. "
                "If SAMPLING_MODE == 'T': draw s_work = torch.randint(0, S, (R_cnt,), dtype=torch.int64, device=device, generator=gen), "
                "and if 'trace' in (KC_MODE, KA_MODE) set F_work = gather_state_vec_gpu(interest_cur, s_work).clone() else F_cur. "
                "Otherwise s_work = s_cur, F_work = F_cur."
            ),
            "inner_step_loop_b_in_range_batch_B": (
                "1) State s_b: if SAMPLING_MODE == 'I', draw u_s = torch.rand((R_cnt,), dtype=torch.float64, device=device, generator=gen) and "
                "s_b = sample_iid_states_gpu(q_cdf_cur, u_s); else s_b = s_work.\n"
                "2) Random draws (exact order): xi = torch.randn((R_cnt,), ...), then u0, u1, u2 = three torch.rand((R_cnt,), ...) with `generator=gen`.\n"
                "3) Gather m_pi_s = Mpi_cur.gather(1, s_b.unsqueeze(1)).squeeze(1), m_mu_s = Mmu_cur.gather(1, s_b.unsqueeze(1)).squeeze(1).\n"
                + action_rule
                + "5) Successor state sp_b & reward rwd:\n"
                "   - If env_idx == 0 (E1): x_s = env_gpu['states'][s_b]; slope = torch.where(u1 < torch.special.ndtr(a), torch.full_like(a, 0.8), torch.full_like(a, -0.8)); ic = 1.0 - slope; "
                "t_val = 2.0*u2 / (ic + sqrt(ic*ic + 4.0*slope*u2)); prop = clamp((t_val*S).to(int64), 0, S-1); sp_b = where(u0 < 0.75, s_b, prop); rwd = exp(-0.5*(a - x_s)^2).\n"
                "   - If env_idx != 0 (E2, E3+, E3-): right = u2 < (0.1 + 0.8*ndtr(direction[s_b]*a + bias[s_b])); "
                "step_dir = where(u1 < speed[s_b], where(right, 1, -1), 0); reset_sp = clamp((u2*S).to(int64), 0, S-1); "
                "local_sp = clamp(s_b + step_dir, 0, S-1); sp_b = where(u0 < reset_prob, reset_sp, local_sp); rwd = env_gpu['rewards'][sp_b].\n"
                "6) TD error & multipliers: delta = rwd + gamma * V_cur.gather(sp_b) - V_cur.gather(s_b); evaluate kc_val, ka_val for ('unit','fixed','exact','trace','learned') using Feta_cur.gather(1, s_b.unsqueeze(1)).squeeze(1) directly for 'learned' (NO `1.0 +`!).\n"
                "7) Charge updates via scatter_add_: TD scatters (eta_w/batch_B)*kc_val*rho*delta to dC_w at s_b "
                "(G2 scatters +(eta_w/batch_B)*kc_val*rho*y_s at s_b and -gamma*(...) at sp_b, plus fy=(eta_y/batch_B)*kc_val*(rho*delta - y_s) to dC_y at s_b; "
                "TC scatters +(eta_w/batch_B)*kc_val*rho*delta at s_b and -(eta_w/batch_B)*gamma*kc_val*rho*y_s at sp_b, plus fy to dC_y at s_b); "
                "Actor scatters torch.where(rho == 0.0, 0.0, (eta_pi/batch_B)*ka_val*rho*delta*(u_pi/(sigma_pi*sigma_pi))) to dC_pi at s_b; "
                "If learned: i_sp = gather_state_vec_gpu(interest_cur, sp_b); f_eta_inc = (eta_f/batch_B)*(i_sp + gamma*rho*Feta_cur.gather(1, s_b.unsqueeze(1)).squeeze(1) - Feta_cur.gather(1, sp_b.unsqueeze(1)).squeeze(1)) scattered to dC_eta at SUCCESSOR sp_b! "
                "If trace: F_work = gather_state_vec_gpu(interest_cur, sp_b) + gamma*rho*F_work. Set s_work = sp_b."
            ),
        },
    }


def _build_macro_runtime_contract(spec: RLConfigSpec) -> Dict[str, Any]:
    if spec.dmft_route == "GAUSSIAN_10_STEP":
        return {
            "module_globals_and_exact_function_signatures": {
                "constants": (
                    f"S = 128, RESET = 0.005, OBJECTIVE_MODE = {spec.objective!r}, SOLVER_MODE = {spec.solver!r}, "
                    f"BEHAVIOR_MODE = {spec.behavior!r}, SAMPLING_MODE = {spec.sampling!r}, KC_MODE = {spec.kc!r}, KA_MODE = {spec.ka!r}"
                ),
                "_is_tensor_healthy": "def _is_tensor_healthy(t: Optional[torch.Tensor]) -> bool",
                "safe_eigh_torch": "def safe_eigh_torch(A: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]",
                "project_psd_sym_torch": "def project_psd_sym_torch(A: torch.Tensor) -> torch.Tensor  # projects symmetric matrix onto PSD cone",
                "single_step_excess_radial_var_runtime": (
                    "def single_step_excess_radial_var_runtime("
                    "env_gpu: Dict[str, Any], gamma: float, delta_m: float, sigma_pi: float, sigma_mu: float, "
                    "eta_w: float, eta_pi: float, batch_B: int, K_phi: torch.Tensor, K_psi: torch.Tensor, "
                    "p_state: torch.Tensor, v_bar: torch.Tensor, m_bar: torch.Tensor, m_mu_bar: torch.Tensor, "
                    "f_bar: Optional[torch.Tensor] = None, active_edge_only: bool = False) -> Tuple[float, float]"
                ),
                "propagate_markov_bridge_runtime": (
                    "def propagate_markov_bridge_runtime(*, "
                    "env_gpu: Dict[str, Any], K_phi: torch.Tensor, K_psi: torch.Tensor, "
                    "P_pows: torch.Tensor, MZ_pows: torch.Tensor, Z_state: torch.Tensor, "
                    "p_in: torch.Tensor, mu_in: torch.Tensor, W_in: torch.Tensor, "
                    "alpha_mu: float, alpha_pi_e0: float, gamma: float, delta_m: float, "
                    "sigma_pi: float, sigma_mu: float, eta_w: float, eta_pi: float, eta_y: float, eta_f: float, "
                    "batch_B: int, zero_reward_only: bool = False, deterministic_c0: bool = False, "
                    "cached_pair: Optional[List[Any]] = None) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]  "
                    "# KEYWORD-ONLY (`*`); returns raw unnormalized `(p_out, M1_out, M2_out)` of shapes `(S,)`, `(S, D)`, `(S, D, D)` where `M1_out[s] = E[c_B * 1_{s_B=s}]`, `M2_out[s] = E[c_B c_B^T * 1_{s_B=s}]`"
                ),
                "propagate_iid_gaussian_runtime": (
                    "def propagate_iid_gaussian_runtime(*, "
                    "env_gpu: Dict[str, Any], K_phi: torch.Tensor, K_psi: torch.Tensor, Z_nodes: torch.Tensor, "
                    "mu: torch.Tensor, W: torch.Tensor, alpha_mu: float, alpha_pi_e0: float, "
                    "gamma: float, delta_m: float, sigma_pi: float, sigma_mu: float, "
                    "eta_w: float, eta_pi: float, eta_y: float, eta_f: float, batch_B: int, "
                    "zero_reward_only: bool = False, deterministic: bool = False) "
                    "-> Tuple[Optional[torch.Tensor], Optional[torch.Tensor], Optional[torch.Tensor]]  "
                    "# KEYWORD-ONLY (`*`); returns conditional `(mu_next, W_next, step_cov)` of shapes `(D,)`, `(D, D)`, `(D, D)` (or `(None, None, None)` on overflow)"
                ),
            },
            "locked_runtime_base_class_header": (
                "class _LockedGaussianRuntimeBase:\n"
                "    # Pre-initialized in `_LockedGaussianRuntimeBase.__init__` (ends by calling `self.cbar, self.Vc = self.total_moments()`):\n"
                "    #   self.env: Dict[str, Any]  (contains 'q': (S,), 'P_mu': (S,S), 'M_Z': (S,S), ...)\n"
                "    #   self.device: torch.device\n"
                "    #   self.K_phi: Tensor(S, S), self.K_psi: Tensor(S, S), self.K_phi_sqrt: Tensor(S, S), self.K_psi_sqrt: Tensor(S, S)\n"
                "    #   self.gamma: float, self.b_mu: float (=delta_m), self.sig_pi: float, self.sig_pi2: float, self.sig_mu: float, self.sig_mu2: float\n"
                "    #   self.eta_w: float, self.eta_pi: float, self.eta_y: float, self.eta_f: float, self.eta_mu_track: float, self.B: int\n"
                "    #   self.sec_names: Tuple[str, ...], self.sec_roles: Tuple[str, ...], self.off_map: Dict[str, int]  (e.g. {'w': 0, 'theta_pi': 128, 'eta': 256})\n"
                "    #   self.has_beta: bool ('theta_mu' in off_map), self.has_y: bool ('y' in off_map), self.has_eta: bool ('eta' in off_map), self.has_exact: bool\n"
                "    #   self.D: int (= len(self.sec_names) * S)\n"
                "    #   self.alpha_mu: float (=1.0), self.alpha_pi_e0: float (=0.0), self.step_num: int (=0), self.diverged: bool (=False)\n"
                "    #   self.max_vs: float (=0.0), self.max_cond_vs: float (=0.0), self.v_crit: float (= inf if BEHAVIOR_MODE=='B' else 0.5*(2*sig_mu2 - sig_pi2))\n"
                "    #   self.excess_var_Uw: float (=0.0), self.excess_var_Uth: float (=0.0)\n"
                "    #   self.is_markov: bool (= SAMPLING_MODE in ('M', 'T'))\n"
                "    #   When `self.is_markov == True`:\n"
                "    #     self.P_pows: Tensor(B+1, S, S), self.MZ_pows: Tensor(B+1, S, S), self.Z_state: Tensor(q_ps, D)\n"
                "    #     self.use_two_phase: bool (= env['has_low_reward_phase'] and SAMPLING_MODE == 'M'), self.exact_zero_phase0: bool (= env['has_zero_atom'])\n"
                "    #     self.p0_vec: Optional[Tensor(S,)], self.mu0_mat: Optional[Tensor(S, D)], self.W0_ten: Optional[Tensor(S, D, D)]  (allocated if use_two_phase else None)\n"
                "    #     self.p1_vec: Tensor(S,), self.mu1_mat: Tensor(S, D), self.W1_ten: Tensor(S, D, D)\n"
                "    #   When `self.is_markov == False` (`SAMPLING_MODE == 'I'`):\n"
                "    #     self.Z_nodes: Tensor(q_nd, D), self.use_two_phase: bool (= env['has_zero_atom']), self.q_zero: float, self.alpha0: float (= q_zero ** B)\n"
                "    #     self.p0_sc: float, self.p1_sc: float, self.mu0_vec: Tensor(D,), self.W0_mat: Tensor(D, D), self.mu1_vec: Tensor(D,), self.W1_mat: Tensor(D, D)\n"
                "    #     self.first_hit_mu: Optional[Tensor(2*S,)], self.first_hit_W: Optional[Tensor(2*S, 2*S)]\n"
                "    #   self.cbar: Tensor(D,), self.Vc: Tensor(D, D)\n"
                "    #\n"
                "    # Inherited locked base helper methods already implemented on `_LockedGaussianRuntimeBase`:\n"
                "    #   @staticmethod def _moments_to_cond(p: Tensor(S,), M1: Tensor(S, D), M2: Tensor(S, D, D)) -> Tuple[Tensor(S, D), Tensor(S, D, D)]\n"
                "    #   def refresh_dynamic_behavior_kernel(self) -> None\n"
                "    #   def _apply_linear_behavior_coupling_on_moments(self) -> None\n"
                "    #   def _update_vs_diagnostics(self) -> None\n"
                "    #   def predict_observables(self) -> Tuple[Dict[str, float], Tensor, Tensor, Tensor]\n"
            ),
            "required_subclass_methods_to_synthesize": {
                "subclass_declaration": "class ClosedGaussianMacroDMFT(_LockedGaussianRuntimeBase):",
                "total_moments": (
                    "@torch.no_grad()\n"
                    "def total_moments(self) -> Tuple[torch.Tensor, torch.Tensor]:\n"
                    "  Implements the exact multi-sector Law of Total Expectation & Total Covariance (`Coq eq34`):\n"
                    "  - If `self.is_markov`: combine phase-0 `(p0_vec, mu0_mat, W0_ten)` (when `self.use_two_phase and self.p0_vec is not None`) "
                    "and phase-1 `(p1_vec, mu1_mat, W1_ten)` over all `S` states: FIRST compute combined global mean `cbar = self.p0_vec @ self.mu0_mat + self.p1_vec @ self.mu1_mat` "
                    "(NEVER center phase-1 before adding phase-0!), THEN `d0 = self.mu0_mat - cbar.unsqueeze(0)`, `d1 = self.mu1_mat - cbar.unsqueeze(0)`, and "
                    "`Vc = sum_{z,s} p_s^{(z)} (W_s^{(z)} + (mu_s^{(z)} - cbar)(mu_s^{(z)} - cbar)^T)`.\n"
                    "  - Else (`SAMPLING_MODE == 'I'`): `cbar = p0_sc * mu0_vec + p1_sc * mu1_vec` and "
                    "`Vc = p0_sc * (W0_mat + outer(mu0_vec - cbar, mu0_vec - cbar)) + p1_sc * (W1_mat + outer(mu1_vec - cbar, mu1_vec - cbar))`.\n"
                    "  Return `(cbar, project_psd_sym_torch(Vc))` of shapes `(self.D,)` and `(self.D, self.D)`."
                ),
                "step": (
                    "@torch.no_grad()\n"
                    "def step(self) -> bool:\n"
                    "  1. If `self.diverged`: return `False`. If `BEHAVIOR_MODE != 'B'`: check pole threshold `self.v_crit <= 0.0` or "
                    "(`self.step_num >= 1` and `self.max_cond_vs >= self.v_crit`); if crossed, set `self.diverged = True` and return `False`.\n"
                    "  2. Let `det0 = (self.step_num == 0)`. For D use only the Gaussian component laws for observables. "
                    "If `BEHAVIOR_MODE != 'D' and self.max_vs < max(0.02, 0.08 * (self.v_crit / 0.68) if math.isfinite(self.v_crit) else 0.08)`, "
                    "evaluate mean fields `vb = self.K_phi @ self.cbar[:S]`, `mb = self.alpha_pi_e0 + (self.K_psi @ self.cbar[S:2*S])`, "
                    "`mmub = self.alpha_mu * self.b_mu + (self.K_psi @ self.cbar[o_mu:o_mu+S] if self.has_beta else zeros_like(mb))`, "
                    "`fb = (1.0 + self.K_psi @ self.cbar[o_eta:o_eta+S]) if self.has_eta else None`, state weights `p_tot_pre` (`p0_vec + p1_vec` or `p1_vec` for Markov; `self.env['q']` for i.i.d.), "
                    "and accumulate `dvw, dvth = single_step_excess_radial_var_runtime(..., active_edge_only=self.use_two_phase)` into `self.excess_var_Uw` and `self.excess_var_Uth` (use a single `if` check once per `step()`, NEVER a `while` loop, and do NOT overwrite `self.max_vs` here!).\n"
                    "  3. Inside `try: ... except FloatingPointError: self.diverged = True; return False`, evolve one batch step `n -> n+1`:\n"
                    "     - If `self.is_markov` and `SAMPLING_MODE == 'T'`: reset batch initial state `p_unif = full((S,), 1/S)` with global `(cbar_pre, Vc_pre) = self.total_moments()` broadcast across `S`, "
                    "call `propagate_markov_bridge_runtime(..., zero_reward_only=False, deterministic_c0=det0)` -> `(p_next, M1_next, M2_next)`, and convert via `self._moments_to_cond`.\n"
                    "     - If `self.is_markov` and `self.use_two_phase`: FIRST perform the mandatory tiny-mass phase merge when `((not self.exact_zero_phase0) or self.has_eta or self.has_y or self.has_beta) and (0.0 < float(self.p0_vec.sum().item()) < 1e-4) and (float(self.p1_vec.sum().item()) > 1e-4)` by combining unnormalized moments `M1_m = self.p0_vec.unsqueeze(1) * self.mu0_mat + self.p1_vec.unsqueeze(1) * self.mu1_mat` and `M2_m = self.p0_vec.view(-1, 1, 1) * (self.W0_ten + torch.einsum('si,sj->sij', self.mu0_mat, self.mu0_mat)) + self.p1_vec.view(-1, 1, 1) * (self.W1_ten + torch.einsum('si,sj->sij', self.mu1_mat, self.mu1_mat))`, setting `self.p1_vec = self.p0_vec + self.p1_vec`, `self.mu1_mat, self.W1_ten = self._moments_to_cond(self.p1_vec, M1_m, M2_m)`, and zeroing `self.p0_vec.zero_()`, `self.mu0_mat.zero_()`, `self.W0_ten.zero_()`; "
                    "propagate active phase-1 `(p1_vec, mu1_mat, W1_ten)` with `zero_reward_only=False, deterministic_c0=False` -> `(p_11, M1_11, M2_11)` (if `p1_vec.sum() > 1e-28` else zeros); "
                    "if `p0_vec.sum() > 1e-28`, set `det_p0 = det0 or (self.exact_zero_phase0 and not self.has_eta and not self.has_y and not self.has_beta)`, create `p0_cache = []`, "
                    "call `propagate_markov_bridge_runtime` twice on `(p0_vec, mu0_mat, W0_ten)` with `cached_pair=p0_cache` — once with `zero_reward_only=False` (`p_0_all, M1_0_all, M2_0_all`) "
                    "and once with `zero_reward_only=True` (`p_00, M1_00, M2_00`) — so exiting active mass is `p_01 = clamp(p_0_all - p_00, min=0.0)`, `M1_01 = M1_0_all - M1_00`, `M2_01 = M2_0_all - M2_00`; "
                    "update `self.p0_vec = p_00`, `(self.mu0_mat, self.W0_ten) = self._moments_to_cond(p_00, M1_00, M2_00)`, `self.p1_vec = p_11 + p_01`, and `(self.mu1_mat, self.W1_ten) = self._moments_to_cond(self.p1_vec, M1_11 + M1_01, M2_11 + M2_01)`.\n"
                    "     - If `self.is_markov` and single-phase (`not self.use_two_phase` and `SAMPLING_MODE == 'M'`): propagate `(p1_vec, mu1_mat, W1_ten)` via `propagate_markov_bridge_runtime(..., zero_reward_only=False, deterministic_c0=det0)` and `self._moments_to_cond`.\n"
                    "     - If `not self.is_markov` (`SAMPLING_MODE == 'I'`): if `not self.use_two_phase`, propagate `(self.mu1_vec, self.W1_mat)` via `propagate_iid_gaussian_runtime(..., zero_reward_only=False, deterministic=det0)` -> `(mu_n, W_n, _)` and assign `self.mu1_vec, self.W1_mat = mu_n, W_n` directly (do NOT wrap `W_n` in `project_psd_sym_torch` inside the inner step). "
                    "If `self.use_two_phase`: if `self.p1_sc > 0.0`, propagate `(self.mu1_vec, self.W1_mat)` with `zero_reward_only=False, deterministic=False` -> `(mu_11, W_11)` and set `M1_11_v = self.p1_sc * mu_11`, `M2_11_m = self.p1_sc * (W_11 + torch.outer(mu_11, mu_11))` (else zeros); "
                    "if `self.p0_sc > 0.0`, set `det_p0 = det0 or ((not self.has_eta) and (not self.has_y) and (not self.has_beta))`, propagate `(self.mu0_vec, self.W0_mat)` twice — once with `zero_reward_only=False, deterministic=det_p0` -> `(mu_0_all, W_0_all)` and once with `zero_reward_only=True, deterministic=det_p0` -> `(mu_00, W_00)` "
                    "(recording `first_hit_mu, first_hit_W` only when `BEHAVIOR_MODE != 'D' and det0 and self.B > 1`) — and compute EXACT probability-weighted unnormalized moments: `p_00_s = self.p0_sc * self.alpha0`, `p_01_s = self.p0_sc * (1.0 - self.alpha0)`, "
                    "`M1_0_all_v = self.p0_sc * mu_0_all`, `M2_0_all_m = self.p0_sc * (W_0_all + torch.outer(mu_0_all, mu_0_all))`, `M1_00_v = p_00_s * mu_00`, `M2_00_m = p_00_s * (W_00 + torch.outer(mu_00, mu_00))`, "
                    "`M1_01_v = M1_0_all_v - M1_00_v`, `M2_01_m = M2_0_all_m - M2_00_m`, then combine `p1_next = self.p1_sc + p_01_s`, `mu1_next = (M1_11_v + M1_01_v) / max(p1_next, 1e-30)`, "
                    "`W1_next = project_psd_sym_torch((M2_11_m + M2_01_m) / max(p1_next, 1e-30) - torch.outer(mu1_next, mu1_next))`, updating `(self.p0_sc, self.mu0_vec, self.W0_mat) = (p_00_s, mu_00, W_00)` and `(self.p1_sc, self.mu1_vec, self.W1_mat) = (p1_next, mu1_next, W1_next)`!\n"
                    "     - Call `self._apply_linear_behavior_coupling_on_moments()`.\n"
                    "  4. Increment `self.step_num += 1`, set `self.cbar, self.Vc = self.total_moments()`, verify `_is_tensor_healthy(self.cbar) and _is_tensor_healthy(self.Vc)` (else `self.diverged = True; return False`), call `self._update_vs_diagnostics()`, and return `True`."
                ),
            },
        }

    micro_ref = _build_micro_runtime_contract(spec)
    physics = micro_ref["mdp_transition_and_sampling_physics"]
    physics["outer_batch_init"] = physics["outer_batch_init"].replace("Mmu_cur=Mmu_cur", "M_mu=Mmu_cur")
    return {
        "module_globals_and_helpers_available": {
            "constants": (
                f"S = 128, RESET = 0.005, OBJECTIVE_MODE = {spec.objective!r}, SOLVER_MODE = {spec.solver!r}, "
                f"BEHAVIOR_MODE = {spec.behavior!r}, SAMPLING_MODE = {spec.sampling!r}, KC_MODE = {spec.kc!r}, KA_MODE = {spec.ka!r}"
            ),
            "active_movable_sectors()": "returns `(sec_names, sec_roles)` where `off_map = {nm: i * S for i, nm in enumerate(sec_names)}`",
            "batched_behavior_laws_gpu(env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu)": "returns dynamic `(q_cur, q_cdf_cur, interest_cur)`",
            "sample_iid_states_gpu(q_cdf_cur, u_s)": "samples state indices `(Q,)` from 1D or 2D `q_cdf_cur`",
            "gather_state_vec_gpu(interest_cur, s_idx)": "gathers `(Q,)` state values from 1D or 2D `interest_cur`",
            "batched_exact_occupancy_gpu(env_gpu, M_pi, gamma, sigma_pi, M_mu=Mmu_cur, q_override=q_cur)": "computes dynamic exact occupancy ratio `f_n^*(s)` of shape `(Q, S)`",
        },
        "env_gpu_dictionary_keys": micro_ref["env_gpu_dictionary_keys"],
        "mdp_transition_and_sampling_physics": micro_ref["mdp_transition_and_sampling_physics"],
        "z_q_particle_matrix_layout": (
            "`z_q` / `z_particles` is a 2D `torch.float64` tensor of shape `(Q, D_tot)` where `D_charge = len(sec_names) * S` and "
            "`D_tot = D_charge + (1 if 'trace' in (KC_MODE, KA_MODE) else 0)`. "
            "Columns are ordered strictly by `active_movable_sectors()`: `cw = z_q[:, :S]`, `cpi = z_q[:, S:2*S]`, "
            "`cmu = z_q[:, off_map['theta_mu']:off_map['theta_mu']+S]` (if `'theta_mu' in off_map`), "
            "`cy = z_q[:, off_map['y']:off_map['y']+S]` (if `'y' in off_map`), "
            "`ceta = z_q[:, off_map['eta']:off_map['eta']+S]` (if `'eta' in off_map`), "
            "and the final column `z_q[:, -1]` stores the emphatic trace `F` (when `has_trace = ('trace' in (KC_MODE, KA_MODE))`, appended as `F_work.unsqueeze(1)` in `z_next`; CRITICAL: at the start of `_ngq_functional_pushforward_step`, if `SAMPLING_MODE == 'T'` you MUST reset `s_work = torch.randint(0, S, (Q,), dtype=torch.int64, device=device, generator=gen)` and `F_work = gather_state_vec_gpu(interest_cur, s_work).clone()`, whereas ONLY for `SAMPLING_MODE != 'T'` do you continue from `s_work = s_q.clone()` and `F_work = z_q[:, -1].clone()`!). "
            "Mean fields over particles `(Q, S)`: `V_cur = cw @ K_phi`, `Mpi_cur = alpha_pi_e0 + (cpi @ K_psi)`, "
            "`Mmu_cur = alpha_mu * delta_m + (cmu @ K_psi if has_beta else 0.0)` (expand scalar to `full_like(Mpi_cur, ...)`), "
            "`Y_field = (cy @ K_phi) if has_y else None`, `Feta_field = (1.0 + ceta @ K_psi) if has_eta else None` (gather directly for `'learned'`, NO extra `1.0 +`), "
            "`Fexact_field = batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi, M_mu=Mmu_cur, q_override=q_cur) if has_exact else None`."
        ),
        "locked_step11": (
            "The runtime integrates |F| and sqrt(cw.T @ K_phi @ cw) with the Step 11 normalized "
            "hinge weights and weighted Bessel covariance. Q is independent of R. Pass the original "
            "particles to the next update. Do not damp, truncate or resample any particle."
        ),
        "required_functions": {
            "_ngq_functional_pushforward_step": (
                "def _ngq_functional_pushforward_step(*, env_idx: int, env_gpu: Dict[str, Any], K_phi: torch.Tensor, K_psi: torch.Tensor, "
                "s_q: torch.Tensor, z_q: torch.Tensor, alpha_mu: float, alpha_pi_e0: float, gamma: float, delta_m: float, "
                "sigma_pi: float, sigma_mu: float, batch_B: int, eta_w: float, eta_pi: float, eta_y: float, eta_f: float, "
                "eta_mu_track: float, gen: torch.Generator) -> Tuple[torch.Tensor, torch.Tensor, float, float]:\n"
                "  Pushes forward all `Q` functional measure particles across `batch_B` inner transitions (accumulating `dC_w, dC_pi` [+ `dC_y`, `dC_eta`] via `scatter_add_` "
                "with `1/batch_B` scaling). After the batch use `cw_next = cw + dC_w`, plus active `cy + dC_y`, `ceta + dC_eta`, `F_work.unsqueeze(1)`. "
                "Use pre-batch cpi, cmu and intercepts throughout. For D only, `pull_r = eta_pi * 0.05`, "
                "`cpi_next = cpi + dC_pi + pull_r * (cmu - cpi)`, `alpha_pi_next = alpha_pi_e0 + pull_r * (alpha_mu * delta_m - alpha_pi_e0)`. "
                "Otherwise `cpi_next = cpi + dC_pi`, `alpha_pi_next = alpha_pi_e0`. "
                "For T/D (`has_beta`), `cmu_next = (1 - eta_mu_track)*cmu + eta_mu_track*cpi` and "
                "`alpha_mu_next = (1 - eta_mu_track)*alpha_mu + (eta_mu_track * alpha_pi_e0 / delta_m if abs(delta_m) > 1e-30 else 0.0)`. "
                "For A/B keep `cmu_next = None` and `alpha_mu_next = float(alpha_mu)`.\n"
                "  CRITICAL RETURN TUPLE ORDER & SHAPES: MUST return `(s_work, z_next, alpha_mu_next, alpha_pi_next)` where FIRST element `s_work` is 1D `int64 (Q,)` "
                "and SECOND element `z_next` is 2D `float64 (Q, D_tot)` (`torch.cat(blocks_next, dim=1)`), THIRD is `float(alpha_mu_next)`, FOURTH is `float(alpha_pi_next)`!"
            ),
        },
    }


def run_isolated_micro_mc_code_agent(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    micro_eqs: List[Dict[str, str]],
    micro_template_path: Path,
    code_validator: ComputeCodeValidator,
    output_compute_dir: Path,
    model: Optional[str] = None,
    prior_micro_stats: Optional[Tuple[int, int, float, int]] = None,
) -> Dict[str, Any]:
    """
    Isolated Microscopic Monte Carlo synthesis & parameter verification.
    Revalidate an existing micro implementation after a downstream interruption.
    Remote work starts only after the paired implementation has been reviewed.
    """
    output_compute_dir.mkdir(parents=True, exist_ok=True)
    bound_micro = _bind_skeleton_constants(micro_template_path.read_text(encoding="utf-8"), spec)

    micro_payload = {
        "config_id": spec.config_id,
        "config_tuple": {
            "objective": spec.objective,
            "solver": spec.solver,
            "behavior": spec.behavior,
            "sampling": spec.sampling,
            "kc": spec.kc,
            "ka": spec.ka,
            "active_sectors": list(spec.active_sectors),
        },
        "certified_stage1_microscopic_equations": micro_eqs,
        "runtime_mdp_and_api_contract": _build_micro_runtime_contract(spec),
    }

    def _validate_micro(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("config_id") != spec.config_id:
            return False, f"Expected config_id {spec.config_id}.", None
        slot_code = stabilize_d_residual(str(parsed.get("slot_code", "")).strip(), spec)
        ok_sem, msg_sem = code_validator.validate_micro_semantics(slot_code, spec)
        if not ok_sem:
            return False, msg_sem, None
        candidate_full = _inject_slot(
            bound_micro, "# === BEGIN_AGENT_MICRO_SLOT ===", "# === END_AGENT_MICRO_SLOT ===", slot_code
        )
        try:
            candidate_full = normalize_trace_observation(candidate_full, spec, "micro")
        except ValueError as exc:
            return False, str(exc), None
        ok_ast, msg_ast = code_validator.validate_ast(
            candidate_full, "run_micro_mc_condition", "macro_dmft_impl", f"{spec.config_id}_micro"
        )
        if not ok_ast:
            return False, msg_ast, None
        ok_pm, msg_pm = code_validator.validate_parameter_mathematics(candidate_full, slot_code, "micro", spec)
        if not ok_pm:
            return False, msg_pm, None
        with tempfile.TemporaryDirectory(prefix="micro_preflight_") as td:
            tmp = Path(td)
            (tmp / "micro_mc_impl.py").write_text(candidate_full, encoding="utf-8")
            ok, diagnostic = code_validator.run_local_smoke_test(tmp, "micro", spec)
            if not ok:
                return False, diagnostic, None
        return True, f"{msg_sem} | {msg_pm.splitlines()[-1]}", {
            "full_code": candidate_full, "parameter_check": msg_pm, "preflight": diagnostic,
        }

    micro_file = output_compute_dir / "micro_mc_impl.py"
    micro_res = None
    if prior_micro_stats and micro_file.is_file():
        cached = micro_file.read_text(encoding="utf-8")
        begin, end = "# === BEGIN_AGENT_MICRO_SLOT ===", "# === END_AGENT_MICRO_SLOT ==="
        if cached.count(begin) == cached.count(end) == 1 and cached.index(begin) < cached.index(end):
            slot = cached.split(begin, 1)[1].split(end, 1)[0].strip()
            valid, diagnostic, candidate = _validate_micro({"config_id": spec.config_id, "slot_code": slot})
            if valid and candidate:
                pt, ct, latency, attempts = prior_micro_stats
                engine.record_verified_checkpoint_agent(
                    agent_id=f"Agent_Code_MicroMC_{spec.config_id}",
                    stage="Stage4_ComputeCodeGeneration",
                    role="Independent 10,000-Trajectory Microscopic Monte Carlo Code Synthesis Agent",
                    output_text=candidate["full_code"], validator_notes=diagnostic,
                    prompt_tokens=pt, completion_tokens=ct, latency_seconds=latency,
                    attempt_count=attempts,
                )
                micro_res = candidate
    if micro_res is None:
        micro_res = engine.invoke_validated_agent(
            agent_id=f"Agent_Code_MicroMC_{spec.config_id}",
            stage="Stage4_ComputeCodeGeneration",
            role="Independent 10,000-Trajectory Microscopic Monte Carlo Code Synthesis Agent",
            system_prompt=SYSTEM_PROMPT_MICRO_CODE,
            input_payload=micro_payload,
            validator_fn=_validate_micro,
            model=model,
            fallback_builder=None,
        )

    full_code_str = str(micro_res["full_code"])
    tmp_micro = output_compute_dir / f".micro_mc_impl.py.tmp.{id(micro_res)}"
    tmp_micro.write_text(full_code_str, encoding="utf-8")
    tmp_micro.replace(micro_file)
    micro_sha256 = hashlib.sha256(full_code_str.encode("utf-8")).hexdigest()

    return {
        "micro_code_file": str(micro_file),
        "micro_code_sha256": micro_sha256,
        "micro_preflight": micro_res["preflight"],
        "micro_parameter_check_output": str(micro_res.get("parameter_check", "")).strip(),
    }


def run_isolated_macro_dmft_code_agent(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    math_results: List[Dict[str, Any]],
    macro_template_path: Path,
    code_validator: ComputeCodeValidator,
    output_compute_dir: Path,
    model: Optional[str] = None,
    certified_micro_code_path: Optional[Path] = None,
) -> Dict[str, Any]:
    """
    Isolated Macroscopic DMFT solver synthesis & parameter verification.
    If `certified_micro_code_path` is already available (e.g., produced by the post-Stage-1
    async Micro-MC thread), also runs the scalar `E1`/`E2` cross-module statistical consistency
    gate inside the retry loop (without exposing any micro source code to the macro agent!).
    """
    output_compute_dir.mkdir(parents=True, exist_ok=True)
    bound_macro = _bind_skeleton_constants(macro_template_path.read_text(encoding="utf-8"), spec)

    is_gaussian_route = (spec.dmft_route == "GAUSSIAN_10_STEP")
    macro_begin = (
        "# === BEGIN_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ==="
        if is_gaussian_route
        else "# === BEGIN_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
    )
    macro_end = (
        "# === END_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ==="
        if is_gaussian_route
        else "# === END_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
    )
    macro_sys_prompt = SYSTEM_PROMPT_MACRO_GAUSSIAN_CODE if is_gaussian_route else SYSTEM_PROMPT_MACRO_NGQ_CODE

    if spec.behavior == "T":
        macro_sys_prompt += (
            "\nBehavior T uses the pre-batch actor. The locked propagators already track the "
            "old actor in all moments. Call self._apply_linear_behavior_coupling_on_moments() "
            "exactly once after propagation for the decaying intercept. Do not mix the new "
            "actor or its innovation into beta."
            if is_gaussian_route else
            "\nBehavior T tracks cpi from the start of the batch. Keep cpi unchanged through "
            "the inner loop and never use cpi_next or dC_pi in cmu_next."
        )
    elif spec.behavior == "D":
        macro_sys_prompt += (
            "\nBehavior D uses the pre-batch actor and beta for both deterministic updates. "
            "The locked propagators already incorporate actor pull and beta tracking into all "
            "charge moments. Pass the current intercepts unchanged to every propagation call. "
            "Call self._apply_linear_behavior_coupling_on_moments() exactly once after propagation "
            "to advance the intercepts. Do not reapply the coupling to the propagated moments."
            if is_gaussian_route else
            "\nBehavior D uses the same pre-batch cpi, cmu and intercepts for actor pull and "
            "beta tracking. Preserve them until both updates are computed. Add the full dC_pi "
            "to the actor only. Never use cpi_next or dC_pi in cmu_next."
        )

    final_steps = [
        {
            "step_code": r["step_code"],
            "title": r["title"],
            "conclusion_latex": r["conclusion_latex"],
        }
        for r in math_results[-3:]
    ]
    macro_payload = {
        "config_id": spec.config_id,
        "dmft_route": spec.dmft_route,
        "config_tuple": {
            "objective": spec.objective,
            "solver": spec.solver,
            "behavior": spec.behavior,
            "sampling": spec.sampling,
            "kc": spec.kc,
            "ka": spec.ka,
            "active_sectors": list(spec.active_sectors),
        },
        "certified_stage2_macro_dynamical_and_noise_equations": final_steps,
        "macro_runtime_api_contract": _build_macro_runtime_contract(spec),
    }

    def _validate_macro(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        if parsed.get("config_id") != spec.config_id:
            return False, f"Expected config_id {spec.config_id}.", None
        slot_code = str(parsed.get("slot_code", "")).strip()
        if not is_gaussian_route:
            slot_code = stabilize_d_residual(slot_code, spec)
        ok_sem, msg_sem = code_validator.validate_macro_semantics(slot_code, spec)
        if not ok_sem:
            return False, msg_sem, None
        candidate_full = _inject_slot(bound_macro, macro_begin, macro_end, slot_code)
        try:
            candidate_full = normalize_trace_observation(candidate_full, spec, "macro")
        except ValueError as exc:
            return False, str(exc), None
        ok_ast, msg_ast = code_validator.validate_ast(
            candidate_full, "run_macro_dmft_condition", "micro_mc_impl", f"{spec.config_id}_macro"
        )
        if not ok_ast:
            return False, msg_ast, None
        ok_pm, msg_pm = code_validator.validate_parameter_mathematics(candidate_full, slot_code, "macro", spec)
        if not ok_pm:
            return False, msg_pm, None
        cross_msg_opt: Optional[str] = None
        with tempfile.TemporaryDirectory(prefix="cross_module_") as td:
            tdp = Path(td)
            (tdp / "macro_dmft_impl.py").write_text(candidate_full, encoding="utf-8")
            ok, diagnostic = code_validator.run_local_smoke_test(tdp, "macro", spec)
            if not ok:
                return False, diagnostic, None
            if certified_micro_code_path is not None and certified_micro_code_path.exists():
                shutil.copy2(certified_micro_code_path, tdp / "micro_mc_impl.py")
                ok_cr, msg_cr = code_validator.run_cross_module_consistency_gate(tdp, spec)
                if not ok_cr:
                    return False, msg_cr, None
                cross_msg_opt = msg_cr
        note = f"{msg_sem} | {msg_pm.splitlines()[-1]}"
        if cross_msg_opt:
            note = f"{note} | {cross_msg_opt}"
        return True, note, {"full_code": candidate_full, "parameter_check": msg_pm, "cross_msg": cross_msg_opt, "preflight": diagnostic}

    macro_res = engine.invoke_validated_agent(
        agent_id=f"Agent_Code_MacroDMFT_{spec.config_id}",
        stage="Stage4_ComputeCodeGeneration",
        role="Independent Macroscopic Dynamical & Noise Matrix Solver Synthesis Agent",
        system_prompt=macro_sys_prompt,
        input_payload=macro_payload,
        validator_fn=_validate_macro,
        model=model,
        fallback_builder=None,
    )

    macro_file = output_compute_dir / "macro_dmft_impl.py"
    full_code_str = str(macro_res["full_code"])
    tmp_macro = output_compute_dir / f".macro_dmft_impl.py.tmp.{id(macro_res)}"
    tmp_macro.write_text(full_code_str, encoding="utf-8")
    tmp_macro.replace(macro_file)

    return {
        "macro_code_file": str(macro_file),
        "macro_preflight": macro_res["preflight"],
        "macro_parameter_check_output": str(macro_res.get("parameter_check", "")).strip(),
        "pre_ssh_consistency_output": macro_res.get("cross_msg"),
    }


def verify_pre_ssh_cross_module_gate(
    *,
    code_validator: ComputeCodeValidator,
    output_compute_dir: Path,
    spec: RLConfigSpec,
) -> str:
    ok_cross, msg_cross = code_validator.run_cross_module_consistency_gate(output_compute_dir, spec)
    if not ok_cross:
        raise RuntimeError(msg_cross)
    return msg_cross


def run_two_independent_compute_code_agents(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    micro_eqs: List[Dict[str, str]],
    math_results: List[Dict[str, Any]],
    micro_template_path: Path,
    macro_template_path: Path,
    code_validator: ComputeCodeValidator,
    output_compute_dir: Path,
    model: Optional[str] = None,
    prior_micro_stats: Optional[Tuple[int, int, float, int]] = None,
) -> Dict[str, Any]:
    micro_info = run_isolated_micro_mc_code_agent(
        engine=engine,
        spec=spec,
        micro_eqs=micro_eqs,
        prior_micro_stats=prior_micro_stats,
        micro_template_path=micro_template_path,
        code_validator=code_validator,
        output_compute_dir=output_compute_dir,
        model=model,
    )
    macro_info = run_isolated_macro_dmft_code_agent(
        engine=engine,
        spec=spec,
        math_results=math_results,
        macro_template_path=macro_template_path,
        code_validator=code_validator,
        output_compute_dir=output_compute_dir,
        model=model,
        certified_micro_code_path=Path(micro_info["micro_code_file"]),
    )
    msg_cross = macro_info.get("pre_ssh_consistency_output") or verify_pre_ssh_cross_module_gate(
        code_validator=code_validator,
        output_compute_dir=output_compute_dir,
        spec=spec,
    )
    return {
        "micro_code_file": micro_info["micro_code_file"],
        "micro_code_sha256": micro_info["micro_code_sha256"],
        "macro_code_file": macro_info["macro_code_file"],
        "micro_parameter_check_output": micro_info["micro_parameter_check_output"],
        "macro_parameter_check_output": macro_info["macro_parameter_check_output"],
        "pre_ssh_consistency_output": msg_cross,
        "preflight": {"micro": micro_info["micro_preflight"], "macro": macro_info["macro_preflight"]},
    }
