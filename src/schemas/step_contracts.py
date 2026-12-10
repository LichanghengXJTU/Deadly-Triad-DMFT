r"""
Configuration-Aware Mathematical, Wolfram (.wls), Lean 4, Coq 8.20, and LaTeX Formula-Slot
Contracts & Precompiled Foundation API Signature Headers for All 1,584 Deadly-Triad RL
Configurations (`V0001`-`V1584`).

Design Principles (v3.0 — Non-Spoon-Fed Specification Architecture):
  1. ZERO Pre-Baked Answer Spoon-Feeding: Contracts specify mathematical objectives,
     multi-sector structural obligations, Wolfram `AssertZero` verification specs, and
     precompiled Lean 4 / Coq 8.20 Foundation API type signatures (`.h`-style declarations
     without target proof bodies), so every stateless agent must genuinely derive and prove
     its step!
  2. Multi-Sector & Sampling Awareness: Explicitly tracks all `spec.active_sectors`
     (`w, \theta^\pi, \theta^\mu`, plus `y` for `G2/TC` and `\eta` for `learned`), dynamic
     multipliers (`1`, `k_0(s)`, `f^*(s)`, `F_{n,b}`, `f_{\eta,n}(s)`), and state-sampling
     laws (`I` i.i.d. stationary `q_\mu`, `M` continuing Markov chain `P_\mu` with B-step
     forward-backward bridge, `T` rollout batch from `p_0`).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Tuple

from core.config_catalog import RLConfigSpec


@dataclass(frozen=True)
class StepContract:
    step_index: int
    step_code: str          # e.g., "Step01"
    slot_key: str           # e.g., "SLOT_STEP_01"
    title: str
    math_objective: str
    structural_obligations: Tuple[str, ...]
    required_wls_assertions: Tuple[str, ...]
    wls_assertion_specs: Dict[str, str]
    required_lean_theorem: str
    lean_foundation_api_header: str
    lean_proof_goal_spec: str
    required_coq_theorem: str
    coq_foundation_api_header: str
    coq_proof_goal_spec: str


def kc_latex(spec: RLConfigSpec) -> str:
    return {
        "unit": "1",
        "fixed": r"k_0(s_{n,b})",
        "exact": r"f^*(s_{n,b})",
        "trace": r"F_{n,b}",
        "learned": r"f_{\eta,n}(s_{n,b})",
    }[spec.kc]


def ka_latex(spec: RLConfigSpec) -> str:
    return {
        "unit": "1",
        "fixed": r"k_0(s_{n,b})",
        "exact": r"f^*(s_{n,b})",
        "trace": r"F_{n,b}",
        "learned": r"f_{\eta,n}(s_{n,b})",
    }[spec.ka]


def active_sector_latex_list(spec: RLConfigSpec) -> str:
    items = ["w", r"\pi", r"\mu"]
    if spec.has_aux_y:
        items.append("y")
    if spec.has_learned_eta:
        items.append(r"\eta")
    return ", ".join(items)


def movable_charge_sector_latex_list(spec: RLConfigSpec) -> str:
    items = ["w", r"\pi"]
    if spec.has_tracked_beta:
        items.append(r"\mu")
    if spec.has_aux_y:
        items.append("y")
    if spec.has_learned_eta:
        items.append(r"\eta")
    return ", ".join(items)


def build_micro_operator_specification(spec: RLConfigSpec) -> Dict[str, str]:
    """
    Provides exact algorithmic operator semantics (matching `catalog.py` & `train_kernels.cu`)
    WITHOUT handing Agent00 pre-written LaTeX strings.
    """
    obj_desc = (
        "Objective J: deployment start law p_0(s) = 1/S (uniform over S=128 states); "
        "state interest function i(s) = (1 - gamma) * p_0(s) / q_mu(s)."
        if spec.objective == "J"
        else "Objective B: stationary behavior start law q_mu(s); state interest function i(s) = 1 (scaled by 1 - gamma = 0.005 in emphatic updates)."
    )
    solver_desc = {
        "TD": "Solver TD (1-step off-policy TD(0)): Critic update M1 accumulates (eta_w / (B * sqrt(N))) * sum_{b=1}^B k_c * rho_{n,b} * Delta_{n,b} * phi(s_{n,b}); NO auxiliary fast-timescale vector y_n.",
        "G2": "Solver G2 (GTD2): Critic update M1 accumulates (eta_w / (B * sqrt(N))) * sum_{b=1}^B k_c * rho_{n,b} * (phi(s_{n,b}) - gamma * phi(s'_{n,b})) * (y_n^T phi(s_{n,b}) / sqrt(N)); include auxiliary equation y_{n+1} = y_n + (eta_y / (B * sqrt(N))) * sum_{b=1}^B (k_c * rho_{n,b} * Delta_{n,b} - y_n^T phi(s_{n,b}) / sqrt(N)) * phi(s_{n,b}).",
        "TC": "Solver TC (TDC): Critic update M1 accumulates (eta_w / (B * sqrt(N))) * sum_{b=1}^B k_c * rho_{n,b} * (Delta_{n,b} * phi(s_{n,b}) - gamma * phi(s'_{n,b}) * (y_n^T phi(s_{n,b}) / sqrt(N))); include auxiliary equation y_{n+1} = y_n + (eta_y / (B * sqrt(N))) * sum_{b=1}^B (k_c * rho_{n,b} * Delta_{n,b} - y_n^T phi(s_{n,b}) / sqrt(N)) * phi(s_{n,b}).",
    }[spec.solver]
    beh_desc = {
        "A": "Behavior A (Frozen Gaussian exploration): a_{n,b} ~ N(m_{mu,n}(s_{n,b}), sigma_mu^2) with frozen parameter vector theta_{n+1}^mu = theta_n^mu (eta_mu = 0, m_{mu,n}(s) = b_mu + (theta_n^mu)^T psi(s)/sqrt(M)); unbounded Gaussian importance ratio rho_{n,b} = pi(a|s)/mu(a|s) = (sigma_mu/sigma_pi)*exp(-R_{n,b}^2/(2*sigma_pi^2) + xi_{n,b}^2/2).",
        "B": "Behavior B (Bounded epsilon-mixture exploration): mu(a|s) = (1 - varepsilon)*pi(a|s) + varepsilon*mu_0(a|s) with frozen baseline parameter theta_{n+1}^mu = theta_n^mu (eta_mu = 0) and bounded importance ratio rho_{n,b} = pi(a_{n,b}|s_{n,b}) / ((1 - varepsilon)*pi(a_{n,b}|s_{n,b}) + varepsilon*mu_0(a_{n,b}|s_{n,b})).",
        "T": "Behavior T (Tracked Gaussian behavior): theta_{n+1}^mu = theta_n^mu + eta_mu * (theta_n^pi - theta_n^mu) tracking target actor parameters; Gaussian importance ratio rho_{n,b} = pi(a|s)/mu(a|s).",
        "D": "Behavior D (Doubly-coupled tracked Gaussian behavior): theta_{n+1}^mu = theta_n^mu + eta_mu * (theta_n^pi - theta_n^mu) AND target actor update M2 includes pull-back penalty -eta_pi * lambda * (theta_n^pi - theta_n^mu); Gaussian importance ratio rho_{n,b} = pi(a|s)/mu(a|s).",
    }[spec.behavior]
    samp_desc = {
        "I": "Sampling I (i.i.d. stationary behavior sampling): s_{n,b} ~ q_mu independently, s'_{n,b} ~ P(. | s_{n,b}, a_{n,b}).",
        "M": "Sampling M (Continuing single-chain Markov trajectory): s_{n,b+1} = s'_{n,b} ~ P(. | s_{n,b}, a_{n,b}) with outer handoff s_{n+1,1} = s_{n,B+1}.",
        "T": "Sampling T (Episodic/rollout batch): s_{n,1} ~ p_0 at each outer update n, then s_{n,b+1} = s'_{n,b} ~ P(. | s_{n,b}, a_{n,b}) for b = 1..B.",
    }[spec.sampling]

    def _w_desc(role_name: str, w_code: str) -> str:
        mapping = {
            "unit": "constant unit weight `1`",
            "fixed": "frozen state weight `k_0(s_{n,b}) = 1 + 0.5 x_{s_{n,b}}`",
            "exact": "current-policy analytical discounted occupancy ratio `f^*(s_{n,b}) = d_{\\pi_n,\\gamma}(s_{n,b}) / q_\\mu(s_{n,b})`",
            "trace": "emphatic followon scalar trace `F_{n,b}` governed by `F_{n,b+1} = i(s'_{n,b}) + \\gamma\\rho_{n,b} F_{n,b}`",
            "learned": "learned linear state-weight field `f_{\\eta,n}(s_{n,b}) = 1 + \\eta_n^\\top \\psi(s_{n,b}) / \\sqrt{M}` governed by `\\eta_{n+1} = \\eta_n + (\\eta_f / (B\\sqrt{M})) \\sum_{b=1}^B (i(s'_{n,b}) + \\gamma\\rho_{n,b} f_{\\eta,n}(s_{n,b}) - f_{\\eta,n}(s'_{n,b})) \\psi(s'_{n,b})`",
        }
        return f"{role_name} (`{w_code}`): {mapping[w_code]}"

    eq_order = ["M1: Critic parameter vector batch update (w_{n+1})", "M2: Target actor parameter vector batch update (\\theta_{n+1}^\\pi)", "M3: Behavior policy parameter vector update (\\theta_{n+1}^\\mu)"]
    idx = 4
    if spec.has_emphatic_trace:
        eq_order.append(f"M{idx}: Emphatic followon trace scalar recursion (F_{{n,b+1}})")
        idx += 1
    if spec.has_aux_y:
        eq_order.append(f"M{idx}: Fast-timescale GTD2/TDC auxiliary vector update (y_{{n+1}})")
        idx += 1
    if spec.has_learned_eta:
        eq_order.append(f"M{idx}: Learned emphatic state-multiplier parameter update (\\eta_{{n+1}})")
        idx += 1
    eq_order.append(f"M{idx}: One-step high-dimensional TD residual projection (\\Delta_{{n,b}})")
    idx += 1
    eq_order.append(f"M{idx}: Policy mean gap (\\tau_{{n,b}}) and sampled target action residual (R_{{n,b}})")
    idx += 1
    eq_order.append(f"M{idx}: Off-policy action importance sampling ratio (\\rho_{{n,b}})")
    idx += 1
    if spec.has_emphatic_trace:
        eq_order.append(f"M{idx}: Objective-induced state interest i(s) & trajectory transition law")

    return {
        "objective_rule": obj_desc,
        "solver_rule": solver_desc,
        "behavior_rule": beh_desc,
        "sampling_rule": samp_desc,
        "critic_multiplier_rule": _w_desc("k_c", spec.kc),
        "actor_multiplier_rule": _w_desc("k_a", spec.ka),
        "required_equation_order": " | ".join(eq_order),
        "active_parameter_sectors": ", ".join(spec.active_sectors),
    }


def format_micro_equations_slot_latex(equations: List[Dict[str, str]]) -> str:
    lines = []
    for item in equations:
        eid = item["eq_id"]
        ltx = item["latex"].strip()
        lines.append(rf"\text{{({eid})}}\quad & {ltx}")
    return " \\\\\n".join(lines)


def build_config_summary_tex(spec: RLConfigSpec) -> str:
    return (
        rf"\textrm{{Objective }} {spec.objective}"
        rf" \;\cdot\; \textrm{{Solver }} \mathrm{{{spec.solver}}}"
        rf" \;\cdot\; \textrm{{Behavior }} {spec.behavior}"
        rf" \;\cdot\; \textrm{{Sampling }} {spec.sampling}"
        rf" \;\cdot\; (k_c, k_a) = (\mathrm{{{spec.kc}}}, \mathrm{{{spec.ka}}})"
    )


# =============================================================================
# Shared Precompiled Lean 4 & Coq 8.20 Foundation API Signature Catalogs
# (Header signatures ONLY — zero pre-solved step modules!)
# =============================================================================

LEAN_FOUNDATIONS_COMMON_HEADER = """-- Read-Only Precompiled `DMFTFoundations` API Signatures (Lean 4.15.0 + Mathlib)
-- `import DMFTFoundations` and `open DMFTFoundations` provide:
abbrev Vec := ℕ → ℝ
abbrev Mat := ℕ → ℕ → ℝ
def sumN : ℕ → (ℕ → ℝ) → ℝ
theorem sumN_ext (n : ℕ) (f g : ℕ → ℝ) (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g
theorem sumN_zero (n : ℕ) : sumN n (fun _ => 0) = 0
theorem sumN_plus (n : ℕ) (f g : ℕ → ℝ) : sumN n (fun i => f i + g i) = sumN n f + sumN n g
theorem sumN_minus (n : ℕ) (f g : ℕ → ℝ) : sumN n (fun i => f i - g i) = sumN n f - sumN n g
theorem sumN_scale_l (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : sumN n (fun i => c * f i) = c * sumN n f
theorem sumN_scale_r (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : sumN n (fun i => f i * c) = sumN n f * c
theorem sumN_comm (n1 n2 : ℕ) (h : ℕ → ℕ → ℝ) : sumN n1 (fun i => sumN n2 (fun j => h i j)) = sumN n2 (fun j => sumN n1 (fun i => h i j))
def dot (N : ℕ) (u v : Vec) : ℝ := sumN N (fun j => u j * v j)
theorem dot_zero_l (N : ℕ) (v : Vec) : dot N (fun _ => 0) v = 0
theorem dot_add_l (N : ℕ) (u1 u2 v : Vec) : dot N (fun j => u1 j + u2 j) v = dot N u1 v + dot N u2 v
theorem dot_sub_l (N : ℕ) (u1 u2 v : Vec) : dot N (fun j => u1 j - u2 j) v = dot N u1 v - dot N u2 v
theorem dot_scale_l (N : ℕ) (c : ℝ) (u v : Vec) : dot N (fun j => c * u j) v = c * dot N u v
structure Param3 where (p_w : Vec) (p_pi : Vec) (p_mu : Vec)
structure ComplexVal where (re_part : ℝ) (im_part : ℝ)
structure NormExpectation (Omega : Type*) where
  E_val : (Omega → ℝ) → ℝ
  E_ext : ∀ f g, (∀ w, f w = g w) → E_val f = E_val g
  E_const : ∀ c, E_val (fun _ => c) = c
  E_lin : ∀ a b f g, E_val (fun w => a * f w + b * g w) = a * E_val f + b * E_val g
"""

COQ_FOUNDATIONS_COMMON_HEADER = """(* Read-Only Precompiled `V0001DMFT` / `V0032DMFT` API Signatures (Coq 8.20.1) *)
(* Standard imports:
   From Coq Require Import Reals Lra.
   From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
   Open Scope R_scope. *)
(* Base types & finite-sum algebra in Step01_03_MicroFGF_Dirac_Fourier:
   Definition Vec := nat -> R.
   Fixpoint sumN (n : nat) (f : nat -> R) : R.
   Lemma sumN_ext : forall n f g, (forall i, (i < n)%nat -> f i = g i) -> sumN n f = sumN n g.
   Lemma sumN_zero : forall n, sumN n (fun _ => 0) = 0.
   Lemma sumN_plus : forall n f g, sumN n (fun i => f i + g i) = sumN n f + sumN n g.
   Lemma sumN_minus : forall n f g, sumN n (fun i => f i - g i) = sumN n f - sumN n g.
   Lemma sumN_scale_l : forall n c f, sumN n (fun i => c * f i) = c * sumN n f.
   Lemma sumN_comm : forall n1 n2 h, sumN n1 (fun i => sumN n2 (fun j => h i j)) = sumN n2 (fun j => sumN n1 (fun i => h i j)).
   Definition dot (N : nat) (u v : Vec) : R := sumN N (fun j => u j * v j).
   Record Param3 := mkParam3 { p_w : Vec; p_pi : Vec; p_mu : Vec }.
   Record ComplexVal := mkC { re_part : R; im_part : R }.
   Record NormExpectation (Omega : Type) := mkNormExp { E_val : (Omega -> R) -> R; ... }. *)
"""


def build_dmft_step_contracts(spec: RLConfigSpec) -> List[StepContract]:
    if spec.dmft_route == "GAUSSIAN_10_STEP":
        return _build_gaussian_10_step_contracts(spec)
    return _build_ngq_11_step_contracts(spec)


# =============================================================================
# Route A: 10-Step High-Dimensional Gaussian DMFT Contracts (Multi-Sector + Markov)
# =============================================================================

def _build_gaussian_10_step_contracts(spec: RLConfigSpec) -> List[StepContract]:
    cid = spec.config_id
    clow = cid.lower()
    kc_s = kc_latex(spec)
    ka_s = ka_latex(spec)
    sec_str = active_sector_latex_list(spec)
    mov_str = movable_charge_sector_latex_list(spec)
    n_mov = 2 + (1 if spec.has_tracked_beta else 0) + (1 if spec.has_aux_y else 0) + (1 if spec.has_learned_eta else 0)

    extra_sector_note = []
    if spec.has_learned_eta:
        extra_sector_note.append(
            "MUST include the 4th active learned-multiplier parameter sector `\\eta_n \\in \\mathbb{R}^M` "
            "(with source `J_n^\\eta`, conjugate `\\hat{\\eta}_n`, coupling `c_\\eta = \\eta_f/(B\\sqrt{M})`, "
            "and field `f_{\\eta,n}(s) = 1 + \\eta_n^\\top\\psi(s)/\\sqrt{M}`)."
        )
    if spec.has_aux_y:
        extra_sector_note.append(
            "MUST include the G2/TC auxiliary critic sector `y_n \\in \\mathbb{R}^N` "
            "(with source `J_n^y`, conjugate `\\hat{y}_n`, and coupling `c_y = \\eta_y/(B\\sqrt{N})`)."
        )
    if "exact" in (spec.kc, spec.ka):
        extra_sector_note.append(
            "MUST preserve the dynamic current-policy analytical occupancy ratio `f^*(s_{n,b}) = d_{\\pi_n,\\gamma}(s_{n,b})/q_\\mu(s_{n,b})`."
        )
    if spec.sampling in ("M", "T"):
        extra_sector_note.append(
            f"Sampling mode is `{spec.sampling}` (Markov trajectory transitions `s_{{n,b+1}} = s'_{{n,b}} \\sim P(\\cdot\\mid s_{{n,b}}, a_{{n,b}})` under behavior kernel `P_\\mu`); "
            "MUST account for Markov marginal conservation and intra-batch B-step state-conditional forward-backward bridge coupling!"
        )
    extra_oblig = tuple(extra_sector_note)

    return [
        StepContract(
            step_index=1,
            step_code="Step01",
            slot_key="SLOT_STEP_01",
            title=f"Step 1: Multi-Sector MSRJD Path Generating Functional Z[J], Markov Law & Importance Ratio ({cid})",
            math_objective=(
                f"Construct the path-space MSRJD Field Generating Functional Z[J] across all active parameter sectors ({sec_str}) "
                f"over n = 0..L, state the sampling transition law (sampling={spec.sampling}) and zero-source normalization Z[0] = 1, "
                f"and expand the action importance ratio rho_{{n,b}} in terms of tau_{{n,b}} and xi_{{n,b}}."
            ),
            structural_obligations=(
                f"Include sources J_n^a for every active parameter sector ({sec_str}) inside Z[J].",
                "Prove exact zero-source unit normalization Z[0] = 1.",
                "Write the exact action residual R_{n,b} = a_{n,b} - m_{\\pi,n}(s_{n,b}) = \\tau_{n,b} + \\sigma_\\mu \\xi_{n,b} and log-importance / mixture ratio identity.",
            ) + extra_oblig,
            required_wls_assertions=("step01_zero_source_norm", "step01_rho_exponent_split"),
            wls_assertion_specs={
                "step01_zero_source_norm": "Define symbolic multi-sector phase `phaseJ = Jw*wn + Jpi*thpin + Jmu*thmun` (+ `Jeta*etan` if learned) inside `Exp[phaseJ]`, apply `/. {Jw -> 0, ...}`, and assert `Z0 - 1 == 0`.",
                "step01_rho_exponent_split": "Set `Ract = tau + sigmu*xi`, compare compact Gaussian log-ratio `-Ract^2/(2*sigpi^2) + xi^2/2` against expanded quadratic form in `(tau, xi)`, and assert their difference simplifies to `0`.",
            },
            required_lean_theorem=f"{clow}_step01_fgf_and_rho_identity",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def zero_sources : ℕ → Param3
def FGF_Z {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param3) (J : ℕ → Param3) : ComplexVal
theorem eq05_fgf_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param3) : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩
def rho_from_densities (m_pi m_mu sig_pi sig_mu a : ℝ) : ℝ
def rho_compact_R (sig_pi sig_mu tau xi : ℝ) : ℝ
def rho_expanded_tau_xi (sig_pi sig_mu tau xi : ℝ) : ℝ
theorem eq02_v0001_gaussian_importance_ratio (m_pi m_mu sig_pi sig_mu xi : ℝ) (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu) :
  rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
  rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step01_fgf_and_rho_identity` in `namespace {cid}Cert` combining "
                "zero-source MSRJD normalization (`FGF_Z ... = ⟨1, 0⟩`), Gaussian importance-ratio density-to-expanded identity "
                "(`rho_from_densities ... = rho_expanded_tau_xi ...`), AND Markov row-stochastic marginal mass conservation "
                "(`sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1` when `sumN S_cnt p_cur = 1` and `∀ s < S_cnt, sumN S_cnt (P_mu s) = 1`)."
            ),
            required_coq_theorem=f"{clow}_step01_fgf_and_rho_identity",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Definition zero_sources : nat -> Param3.
   Definition FGF_Z {Omega : Type} (E : NormExpectation Omega) (L N M : nat) (X_traj : Omega -> nat -> Param3) (J : nat -> Param3) : ComplexVal.
   Theorem eq05_fgf_zero_source_normalization : forall {Omega : Type} (E : NormExpectation Omega) L N M X_traj, FGF_Z E L N M X_traj zero_sources = mkC 1 0.
   Theorem eq02_v0001_gaussian_importance_ratio : forall m_pi m_mu sig_pi sig_mu xi, 0 < sig_pi -> 0 < sig_mu ->
     rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi /\\
     rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi.
   In V0032DMFT.V0032_Step01_06_Micro_Fourier_MacroAction:
   Theorem v0032_eq00_markov_marginal_mass_conservation : forall S_cnt p_cur P_mu,
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur. *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step01_fgf_and_rho_identity` establishing zero-source generating functional normalization, "
                "Gaussian importance-ratio expansion (`rho_from_densities = rho_expanded_tau_xi`), and Markov marginal mass conservation."
            ),
        ),
        StepContract(
            step_index=2,
            step_code="Step02",
            slot_key="SLOT_STEP_02",
            title=f"Step 2: Multi-Sector Dirac Delta Path-Integral Embedding & Exact Operator Forces ({cid})",
            math_objective=(
                f"Embed all active parameter updates ({sec_str}) and batch local fields (\\Delta_{{n,b}}, \\tau_{{n,b}}"
                + (", f_{\\eta,n}(s)" if spec.has_learned_eta else "")
                + (", y_n^\\top\\phi(s)/\\sqrt{N}" if spec.has_aux_y else "")
                + f") into the MSRJD path integral via exact Dirac delta distributions with couplings c_a = \\eta_a / (B\\sqrt{{N_a}}) "
                f"and exact configuration forces F_{{n,b}}^w (with k_c = {kc_s}), F_{{n,b}}^\\pi (with k_a = {ka_s})"
                + (", and F_{n,b}^\\eta = i(s'_{n,b}) + \\gamma\\rho_{n,b}f_{\\eta,n}(s_{n,b}) - f_{\\eta,n}(s'_{n,b})." if spec.has_learned_eta else ".")
            ),
            structural_obligations=(
                "Write explicit Dirac delta factors `\\delta(...)` for every active parameter vector update and every local projected field.",
                f"Define exact scaled couplings `c_w = \\eta_w/(B\\sqrt{{N}})`, `c_\\pi = \\eta_\\pi/(B\\sqrt{{M}})`" + (", `c_\\eta = \\eta_f/(B\\sqrt{M})`" if spec.has_learned_eta else "") + ".",
                f"Write explicit per-step forces using exact `k_c = {kc_s}` and `k_a = {ka_s}`.",
            ) + extra_oblig,
            required_wls_assertions=("step02_td_residual_decomp", "step02_force_and_coupling_scaling"),
            wls_assertion_specs={
                "step02_td_residual_decomp": "Verify high-dimensional TD residual projection `(wR*phis)/Sqrt[Ndim] + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim] == ((wR - wn)*phis + gamma*wn*phisp)/Sqrt[Ndim]`.",
                "step02_force_and_coupling_scaling": "Verify batch coupling & active-sector force factorization (including `kw = Sqrt[Bbatch]*cw` and multiplier/learned residual decomposition without trivial `A - A`).",
            },
            required_lean_theorem=f"{clow}_step02_dirac_embedding_and_td_decomp",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def dirac_eval {Y : Type*} (target : Y) (G : Y → ℝ) : ℝ := G target
theorem eq06_dirac_embedding_elimination {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
  dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
def proj_V (N : ℕ) (phi : ℕ → Vec) (w : Vec) (s : ℕ) : ℝ := (Real.sqrt (N : ℝ))⁻¹ * dot N w (phi s)
theorem eq03_v0001_td_residual_decomp (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) :
  proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
  (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step02_dirac_embedding_and_td_decomp` in `namespace {cid}Cert` establishing nested "
                "multi-constraint `dirac_eval` elimination, exact `proj_V` TD residual decomposition, and active-sector force/residual "
                "algebraic factorization (including the learned emphatic residual `(i_sp + gamma * rho * f_s - f_sp) = (i_sp - f_sp) + gamma * rho * f_s` when applicable)."
            ),
            required_coq_theorem=f"{clow}_step02_dirac_embedding_and_td_decomp",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Definition dirac_eval {Y : Type} (target : Y) (G : Y -> R) : R := G target.
   Theorem eq06_dirac_embedding_elimination : forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1).
   Definition proj_V (N : nat) (phi : nat -> Vec) (w : Vec) (s : nat) : R.
   Theorem eq03_v0001_td_residual_decomp : forall N gamma phi w w_R s s_next,
     0 < INR N ->
     proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)). *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step02_dirac_embedding_and_td_decomp` combining `dirac_eval` elimination, "
                "`eq03_v0001_td_residual_decomp` (note hypothesis `0 < INR N`), and multi-sector multiplier force decomposition."
            ),
        ),
        StepContract(
            step_index=3,
            step_code="Step03",
            slot_key="SLOT_STEP_03",
            title=f"Step 3: Fourier Integral Representation & Multi-Sector Random-Feature Current Split ({cid})",
            math_objective=(
                f"Introduce Fourier conjugate fields (\\hat{{w}}_n, \\hat{{\\theta}}_n^\\pi, \\hat{{\\theta}}_n^\\mu"
                + (", \\hat{\\eta}_n" if spec.has_learned_eta else "")
                + (", \\hat{y}_n" if spec.has_aux_y else "")
                + ", \\hat{\\Delta}_{n,b}, \\hat{\\tau}_{n,b}"
                + (", \\hat{f}_{\\eta,n,b}" if spec.has_learned_eta else "")
                + ") and factorize the total Fourier action exactly into feature-independent kinematic action \\mathcal{S}_{\\mathrm{kin}} "
                "plus linear random-feature currents acoplando \\phi(s_{n,b}), \\phi(s'_{n,b}), \\psi(s_{n,b})"
                + (", and \\psi(s'_{n,b})." if spec.has_learned_eta else ".")
            ),
            structural_obligations=(
                "Include explicit conjugate fields `\\hat{...}` for ALL active parameter sectors and local fields.",
                "Write explicit linear random-feature currents `\\mathcal{J}_{n,b}^\\phi`, `\\mathcal{J}_{n,b}^{\\phi'}`, `\\mathcal{J}_{n,b}^\\psi`"
                + (", and `\\mathcal{J}_{n,b}^{\\psi'}` (carrying `-c_\\eta F_{n,b}^\\eta \\hat{\\eta}_n` at successor state `s'_{n,b}`)" if spec.has_learned_eta else "") + ".",
            ) + extra_oblig,
            required_wls_assertions=("step03_fourier_current_split",),
            wls_assertion_specs={
                "step03_fourier_current_split": (
                    "Construct the full multi-sector Fourier exponent `SfourierLHS` (including `Xhateta*(Xnexteta - Xneta - ceta*Feta*psisp)` "
                    "and `fhat*(flsp - (1 + invSM*Xneta*psisp))` when learned) and verify `Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis"
                    + (" + Jpsip*psisp" if spec.has_learned_eta else "")
                    + ")] == 0`."
                ),
            },
            required_lean_theorem=f"{clow}_step03_multi_iteration_fourier_split",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure AuxFieldsB where
  Del_b : ℕ → ℝ
  tau_b : ℕ → ℝ
  Delhat_b : ℕ → ℝ
  tauhat_b : ℕ → ℝ
  Fw_b : ℕ → ℝ
  Fpi_b : ℕ → ℝ
  Fmu_b : ℕ → ℝ
def S_fourier_step_LHS (N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ) (phi psi : ℕ → Vec) (w_R : Vec) (Xn Xnext Xhat J_n : Param3) (aux : AuxFieldsB) (s_of s_next_of : ℕ → ℕ) : ℝ
def S_kin_src_aux_step (N M B : ℕ) (b_mu : ℝ) (Xn Xnext Xhat J_n : Param3) (aux : AuxFieldsB) : ℝ
def S_feature_linear_step (N M B : ℕ) (gamma cw cpi cmu : ℝ) (phi psi : ℕ → Vec) (w_R : Vec) (Xn Xhat : Param3) (aux : AuxFieldsB) (s_of s_next_of : ℕ → ℕ) : ℝ
theorem dot_sumN_swap (D B : ℕ) (c : ℝ) (u : Vec) (coef : ℕ → ℝ) (feat : ℕ → Vec) :
  dot D u (fun j => c * sumN B (fun b => coef b * feat b j)) = sumN B (fun b => dot D (fun j => c * coef b * u j) (feat b))
theorem eq07b_multi_iteration_fourier_split (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ) (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
  (X_path Xhat_path J_path : ℕ → Param3) (aux_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ) :
  sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
  sumN L (fun n => S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
  sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step03_multi_iteration_fourier_split` in `namespace {cid}Cert` proving the multi-iteration "
                "Fourier kinematic/feature-current factorization (extending `eq07b_multi_iteration_fourier_split` with any extra active sector current via `dot_sumN_swap` / `dot_add_r`)."
            ),
            required_coq_theorem=f"{clow}_step03_multi_iteration_fourier_split",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Record AuxFieldsB := mkAuxB { Del_b : nat -> R; tau_b : nat -> R; Delhat_b : nat -> R; tauhat_b : nat -> R; Fw_b : nat -> R; Fpi_b : nat -> R; Fmu_b : nat -> R }.
   Theorem eq07b_multi_iteration_fourier_split :
     forall (L N M B : nat) (gamma b_mu cw cpi cmu : R) (phi psi : nat -> nat -> Vec) (w_R : Vec)
            (X_path Xhat_path J_path : nat -> Param3) (aux_path : nat -> AuxFieldsB) (s_of s_next_of : nat -> nat -> nat),
       sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
       sumN L (fun n => S_kin_src_aux_step N M B b_mu (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)) +
       sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)). *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step03_multi_iteration_fourier_split` certifying the multi-iteration Fourier split into kinematic + linear random-feature currents."
            ),
        ),
        StepContract(
            step_index=4,
            step_code="Step04",
            slot_key="SLOT_STEP_04",
            title=f"Step 4: High-Dimensional Quenched Feature Gaussian Average & Bilinear Action S_GA ({cid})",
            math_objective=(
                "Average over the quenched random feature matrices (\\Phi, \\Psi) in the high-dimensional thermodynamic limit "
                "N, M -> \\infty using Gaussian characteristic functional integration E[exp(i J^T g)] = exp(-1/2 J^T K J), "
                "obtaining the limiting Gram kernel K^*(s,s') = 1 + x_s x_{s'} + \\delta_{s,s'} and the exact bilinear post-averaged action \\mathcal{S}_{\\mathrm{GA}}."
            ),
            structural_obligations=(
                "State both the limiting Gram kernel `K^*(s,s') = 1 + x_s x_{s'} + \\delta_{s,s'}` and the quadratic bilinear action `\\mathcal{S}_{\\mathrm{GA}}` across all active feature currents from Step 3.",
            ) + extra_oblig,
            required_wls_assertions=("step04_gaussian_fourier_mgf", "step04_bilinear_current_expansion"),
            wls_assertion_specs={
                "step04_gaussian_fourier_mgf": "Evaluate `Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) - Jcurr*g], {g, -Infinity, Infinity}]` with `DeclarePositive[\"Kvar\"]` and assert it equals `Exp[(1/2)*Kvar*Jcurr^2]`.",
                "step04_bilinear_current_expansion": "Write `Scompact` as `-(1/2)` times the quadratic Gram form of `J1, J2, J3` (plus `J4` if learned) and write out the explicit polynomial sum `Sexplicit` (NEVER `Expand[Scompact]`! Write explicit bilinear terms!) and assert `Simplify[Scompact - Sexplicit] == 0`.",
            },
            required_lean_theorem=f"{clow}_step04_gaussian_bilinear_expansion",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure KernelBlocks where (mat_pp : Mat) (mat_pp' : Mat) (mat_p'p' : Mat) (mat_ppsi : Mat) (mat_p'psi : Mat) (mat_ss : Mat)
def blin (D1 D2 : ℕ) (A : Mat) (u v : Vec) : ℝ := sumN D1 (fun i => sumN D2 (fun j => u i * A i j * v j))
def S_GA_compact_LHS (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) : ℝ
def S_GA_expanded_RHS (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) : ℝ
theorem eq08_gaussian_factor_quadratic_identity (D K_dim : ℕ) (L_mat : Mat) (q : Vec) :
  -(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) = -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
theorem eq10_post_feature_average_36_term_expansion (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3)
  (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i) (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_step04_gaussian_bilinear_expansion` in `namespace {cid}Cert` establishing the Gaussian quadratic factor identity and exact 36-term bilinear expansion.",
            required_coq_theorem=f"{clow}_step04_gaussian_bilinear_expansion",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Additional import: From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
   Record KernelBlocks := mkKB { mat_pp : Mat; mat_pp' : Mat; mat_p'p' : Mat; mat_ppsi : Mat; mat_p'psi : Mat; mat_ss : Mat }.
   Theorem eq08_gaussian_factor_quadratic_identity : forall D K_dim L_mat q,
     - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q.
   Theorem eq10_post_feature_average_36_term_expansion :
     forall N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat,
       (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
       (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
       S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat. *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step04_gaussian_bilinear_expansion` certifying the Gaussian feature-average quadratic identity and bilinear expansion.",
        ),
        StepContract(
            step_index=5,
            step_code="Step05",
            slot_key="SLOT_STEP_05",
            title=f"Step 5: Multi-Sector Collective DMFT Order Parameters (H, U, Q) & Quadratic Multiplier Scaling ({cid})",
            math_objective=(
                f"Group all post-feature-averaged bilinear terms from Step 4 into collective macroscopic order parameters: "
                f"local-field covariances H_{{uv,n}}, cross-response fields U_{{a,u,n}}, and force second-moment order parameters "
                f"Q_{{ac,n}} across all active sectors a,c \\in \\{{{sec_str}\\}}, explicitly exhibiting linear vs quadratic multiplier scaling "
                f"(k_c = {kc_s}, k_a = {ka_s} -> k_c^2, k_c k_a, k_a^2)."
            ),
            structural_obligations=(
                "Define `H_{uv,n}`, `U_{a,u,n}`, and `Q_{ac,n}` explicitly.",
                f"Span ALL active sectors `a, c \\in \\{{{sec_str}\\}}` in `Q_{{ac,n}}` and show quadratic multiplier scaling `(k_c)^2`, `k_c k_a`, `(k_a)^2`!",
            ) + extra_oblig,
            required_wls_assertions=("step05_op_grouping_identity", "step05_quadratic_multiplier_Q_blocks"),
            wls_assertion_specs={
                "step05_op_grouping_identity": "Verify exact polynomial equality between the bilinear current action `Scompact` and the order-parameter grouped form `Sgrouped` in `(HDD, HDt, Htt, UwD, ..., Qww, Qpp, Qwp)`.",
                "step05_quadratic_multiplier_Q_blocks": "Verify that substituting `Fw = kc*Gw`, `Fpi = ka*Gpi` (+ `Feta = epsf` if learned) into the conjugate noise quadratic form factors out `kc^2`, `kc*ka`, `ka^2` (and `kc*epsf`, `ka*epsf`, `epsf^2` if learned).",
            },
            required_lean_theorem=f"{clow}_step05_grouped_order_parameters",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """-- From DMFTFoundations (Section 2):
def h_DD (N : ℕ) (KB : KernelBlocks) (inv_N gamma : ℝ) (w_R w : Vec) : ℝ
def h_Dtau (N M : ℕ) (KB : KernelBlocks) (inv_sNM gamma : ℝ) (w_R w th_pi th_mu : Vec) : ℝ
def h_tautau (M : ℕ) (KB : KernelBlocks) (inv_M : ℝ) (th_pi th_mu : Vec) : ℝ
def r_wD (N : ℕ) (KB : KernelBlocks) (inv_sN gamma : ℝ) (w_R w what : Vec) : ℝ
def r_wtau (N M : ℕ) (KB : KernelBlocks) (inv_sM : ℝ) (what th_pi th_mu : Vec) : ℝ
def r_piD (N M : ℕ) (KB : KernelBlocks) (inv_sN gamma : ℝ) (w_R w thhat_pi : Vec) : ℝ
def r_pitau (M : ℕ) (KB : KernelBlocks) (inv_sM : ℝ) (th_pi th_mu thhat_pi : Vec) : ℝ
def r_muD (N M : ℕ) (KB : KernelBlocks) (inv_sN gamma : ℝ) (w_R w thhat_mu : Vec) : ℝ
def r_mutau (M : ℕ) (KB : KernelBlocks) (inv_sM : ℝ) (th_pi th_mu thhat_mu : Vec) : ℝ
theorem eq11_S_GA_grouped_by_order_parameters (N M : ℕ) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) :
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    (-(1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
  + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w - (cw * Fw) * ytau * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
     - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi - (cpi * Fpi) * ytau * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
     - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu - (cmu * Fmu) * ytau * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
  + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
     - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step05_grouped_order_parameters` in `namespace {cid}Cert` proving the order-parameter grouping identity "
                "AND the quadratic multiplier scaling `(kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)` (+ 4-sector learned second-moment identity when `learned` is active)."
            ),
            required_coq_theorem=f"{clow}_step05_grouped_order_parameters",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq11_S_GA_grouped_by_order_parameters : forall N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat, ...
   Theorem eq38_learned_4sector_coupled_second_moment_expansion :
     forall eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma,
       sig_pi2 <> 0 ->
       let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
       let h_w := eta_w * kc_v * rho * delta in
       let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
       let h_eta := eta_f * eps_f in
       (h_eta^2 = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2))) /\\
       (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s)) /\\
       (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s)). *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step05_grouped_order_parameters` combining `eq11_S_GA_grouped_by_order_parameters` "
                + ("and `eq38_learned_4sector_coupled_second_moment_expansion`." if spec.has_learned_eta else "and quadratic multiplier scaling.")
            ),
        ),
        StepContract(
            step_index=6,
            step_code="Step06",
            slot_key="SLOT_STEP_06",
            title=f"Step 6: Conjugate Lagrange Multipliers & Three-Part Macroscopic Action Split ({cid})",
            math_objective=(
                "Enforce all collective order parameters \\mathcal{O} = (H, U, Q) via conjugate Lagrange multipliers "
                "\\Lambda = (\\Lambda_H, \\Lambda_U, \\Lambda_Q) and prove exact Lagrange cancellation so "
                "\\mathcal{S}_{\\mathrm{macro}} = \\mathcal{S}_{\\mathrm{pair}}[\\mathcal{O},\\Lambda] + \\mathcal{S}_{\\mathrm{AC}}[X,\\hat{X};\\mathcal{O},\\Lambda] "
                "+ \\sum_{b=1}^B \\mathcal{S}_{\\mathrm{traj},b} \\equiv \\sum_{b=1}^B \\mathcal{S}_{\\mathrm{GA},b}."
            ),
            structural_obligations=(
                "Write out `\\mathcal{S}_{\\mathrm{pair}}`, `\\mathcal{S}_{\\mathrm{AC}}`, and `\\mathcal{S}_{\\mathrm{traj},b}` explicitly with `\\Lambda`.",
                "Demonstrate exact identity `\\mathcal{S}_{\\mathrm{pair}} + \\mathcal{S}_{\\mathrm{AC}} + \\sum_{b=1}^B \\mathcal{S}_{\\mathrm{traj},b} = \\sum_{b=1}^B \\mathcal{S}_{\\mathrm{GA},b}`.",
            ),
            required_wls_assertions=("step06_macro_three_part_cancellation",),
            wls_assertion_specs={
                "step06_macro_three_part_cancellation": "Define `Spair`, `SAC`, `StrajSum`, and `SGAsum` across all active sectors with `cw = kw/Sqrt[Bbatch], cpi = kpi/Sqrt[Bbatch]` (+ `ceta = keta/Sqrt[Bbatch]` if learned) and assert `Simplify[(Spair + SAC + StrajSum) - SGAsum] == 0`.",
            },
            required_lean_theorem=f"{clow}_step06_macro_action_three_part_split",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure CollectiveOP where (H_DD H_Dtau H_tautau U_wD U_wtau U_piD U_pitau U_muD U_mutau Q_ww Q_pipi Q_mumu Q_wpi Q_wmu Q_pimu : ℝ)
structure ConjugateOP where (LH_DD LH_Dtau LH_tautau LU_wD LU_wtau LU_piD LU_pitau LU_muD LU_mutau LQ_ww LQ_pipi LQ_mumu LQ_wpi LQ_wmu LQ_pimu : ℝ)
def S_collective_pair (B_real : ℝ) (OP : CollectiveOP) (L : ConjugateOP) : ℝ
def S_AC_exponent (N M : ℕ) (KB : KernelBlocks) (B_real inv_sN inv_sM gamma kw kpi kmu : ℝ) (w_R : Vec) (X Xhat : Param3) (OP : CollectiveOP) (L : ConjugateOP) : ℝ
def S_traj_single_exponent (cw cpi cmu yD ytau Fw Fpi Fmu : ℝ) (OP : CollectiveOP) (L : ConjugateOP) : ℝ
theorem eq12_macro_action_three_part_split (N M B : ℕ) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : ℝ) (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : ℕ → ℝ) (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B) :
  let B_r := (B : ℝ); let cw := kw / Real.sqrt B_r; let cpi := kpi / Real.sqrt B_r; let cmu := kmu / Real.sqrt B_r
  OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w →
  OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu →
  OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu →
  OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w →
  OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu →
  OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi →
  OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi →
  OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu →
  OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu →
  B_r * OP.Q_ww = sumN B (fun b => Fw b * Fw b) →
  B_r * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b) →
  B_r * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b) →
  B_r * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b) →
  B_r * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b) →
  B_r * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b) →
  S_collective_pair B_r OP L + S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_step06_macro_action_three_part_split` in `namespace {cid}Cert` proving exact 3-part macroscopic action decomposition.",
            required_coq_theorem=f"{clow}_step06_macro_action_three_part_split",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step04_06_GaussFeature_OP_MacroAction:
   Record CollectiveOP := mkOP { H_DD : R; H_Dtau : R; H_tautau : R; U_wD : R; U_wtau : R; U_piD : R; U_pitau : R; U_muD : R; U_mutau : R; Q_ww : R; Q_pipi : R; Q_mumu : R; Q_wpi : R; Q_wmu : R; Q_pimu : R }.
   Record ConjugateOP := mkConj { LH_DD : R; LH_Dtau : R; LH_tautau : R; LU_wD : R; LU_wtau : R; LU_piD : R; LU_pitau : R; LU_muD : R; LU_mutau : R; LQ_ww : R; LQ_pipi : R; LQ_mumu : R; LQ_wpi : R; LQ_wmu : R; LQ_pimu : R }.
   Theorem eq12_macro_action_three_part_split :
     forall (N M B : nat) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : R)
            (w_R : Vec) (X Xhat : Param3) (yD ytau Fw Fpi Fmu : nat -> R) (OP : CollectiveOP) (L : ConjugateOP),
       (0 < B)%nat -> ... ->
       S_collective_pair (INR B) OP L + S_AC_exponent N M KB (INR B) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
       sumN B (fun b => S_traj_single_exponent (kw / sqrt (INR B)) (kpi / sqrt (INR B)) (kmu / sqrt (INR B)) (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
       sumN B (fun b => S_GA_expanded_RHS N M KB (kw / sqrt (INR B)) (Fw b) (yD b) inv_sN gamma (kpi / sqrt (INR B)) (Fpi b) (kmu / sqrt (INR B)) (Fmu b) (ytau b) inv_sM w_R X Xhat). *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step06_macro_action_three_part_split` certifying the 3-part Lagrange-multiplier macroscopic action split.",
        ),
        StepContract(
            step_index=7,
            step_code="Step07",
            slot_key="SLOT_STEP_07",
            title=f"Step 7: Saddle-Point Stationarity, MSRJD Causal Vanishing & Kernel-Span Reduction ({cid})",
            math_objective=(
                f"Apply variational stationarity \\delta\\mathcal{{S}}_{{\\mathrm{{macro}}}}/\\delta\\Lambda = 0 and "
                f"\\delta\\mathcal{{S}}_{{\\mathrm{{macro}}}}/\\delta\\mathcal{{O}} = 0 together with MSRJD causal unit normalization Z[0] = 1 "
                f"to prove U_{{a,u,n}}^* = 0, \\Lambda_{{H,n}}^* = 0, \\Lambda_{{Q,n}}^* = 0, and \\mathcal{{S}}_{{\\mathrm{{pair}}}}^* = 0, "
                f"projecting all {n_mov} movable parameter sectors ({mov_str}) losslessly onto S-dimensional charge coordinates c_{{a,n}} \\in \\mathbb{{R}}^S."
            ),
            structural_obligations=(
                "Prove `U_{a,u,n}^* = 0`, `\\Lambda_{H,n}^* = 0`, `\\Lambda_{Q,n}^* = 0`, and `\\mathcal{S}_{\\mathrm{pair}}^* = 0`.",
                f"State the lossless kernel-span charge projection (`V_{{w,n}} = K_\\phi c_{{w,n}}`, `m_{{\\pi,n}} = K_\\psi c_{{\\pi,n}}`"
                + (", `f_{\\eta,n} = 1 + K_\\psi c_{\\eta,n}`" if spec.has_learned_eta else "")
                + f") spanning `{n_mov}S` movable charge coordinates.",
            ),
            required_wls_assertions=("step07_variational_gateaux_diff", "step07_causal_kernel_span_projection"),
            wls_assertion_specs={
                "step07_variational_gateaux_diff": "Differentiate `SpairLt + SACLt + StrajLt` with respect to perturbation parameter `t` via `D[..., t] /. t -> 0` and assert equality with the self-consistency variation `(Bbatch/2)*dLH*(H - hval) + Bbatch*dLU*(U - rval) + (Bbatch/2)*dLQ*(Q - Fsq)`.",
                "step07_causal_kernel_span_projection": "Verify 2x2 matrix kernel-span projection `wVec = (1/Sqrt[Ndim])*Dot[Transpose[PhiM], cwVec]; VwLHS = (1/Sqrt[Ndim])*Dot[PhiM, wVec]; Kphi = (1/Ndim)*Dot[PhiM, Transpose[PhiM]]; AssertZero[..., Simplify[VwLHS - Dot[Kphi, cwVec]]]`.",
            },
            required_lean_theorem=f"{clow}_step07_causal_saddle_reduction",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def zero_U_OP (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ) : CollectiveOP
def zero_LQ_LH_Conj (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) : ConjugateOP
theorem eq16_causal_saddle_traj_and_susceptibility_reduction (N M : ℕ) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ) (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) (w_R : Vec) (X Xhat : Param3) :
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 = -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
  S_collective_pair B_r OP0 L0 = 0 ∧
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
    -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w + LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
            LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi + LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
            LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu + LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
    (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
               kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
               2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu + 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_step07_causal_saddle_reduction` in `namespace {cid}Cert` proving causal trajectory reduction and `S_collective_pair = 0`.",
            required_coq_theorem=f"{clow}_step07_causal_saddle_reduction",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST.
   Definition zero_U_OP (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R) : CollectiveOP.
   Definition zero_LQ_LH_Conj (LUwd LUwt LUpd LUpt LUmd LUmt : R) : ConjugateOP.
   Theorem eq16_causal_saddle_traj_and_susceptibility_reduction :
     forall (N M : nat) (KB : KernelBlocks)
            (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
            (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
            (LUwd LUwt LUpd LUpt LUmd LUmt : R) (w_R : Vec) (X Xhat : Param3),
       let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
       let L0  := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
       S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 = - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt) /\\
       S_collective_pair B_r OP0 L0 = 0 /\\
       S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
       - B_r * (  LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
                + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
                + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
                + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
                + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
                + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
       - (1 / 2) * (  kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                    + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                    + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                    + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                    + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                    + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)). *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step07_causal_saddle_reduction` certifying causal MSRJD saddle reduction and `S_collective_pair = 0`.",
        ),
        StepContract(
            step_index=8,
            step_code="Step08",
            slot_key="SLOT_STEP_08",
            title=f"Step 8: Dual Hubbard-Stratonovich Transformations & Multi-Sector Effective Langevin Dynamics ({cid})",
            math_objective=(
                f"Perform dual Hubbard-Stratonovich completions of squares on (1) the trajectory local-field quadratic action "
                f"to obtain the Gaussian local-field law (\\Delta_{{n,b}}, \\tau_{{n,b}}) \\sim \\mathcal{{N}}(\\mu_n, C_n), and "
                f"(2) the multi-sector conjugate quadratic form \\hat{{X}}_n^\\top D_n^{{\\mathrm{{HST}}}} \\hat{{X}}_n across active sectors ({sec_str}), "
                f"integrating out \\hat{{X}}_n to obtain the decoupled stochastic DMFT Langevin update X_{{n+1}} = X_n + \\bar{{b}}_n(X_n) + \\zeta_n^{{\\mathrm{{HST}}}}."
            ),
            structural_obligations=(
                "Write both the conditional Gaussian local-field distribution `\\mathcal{N}(\\mu_n, C_n)` and the multi-sector Langevin equation with `\\zeta_n^{\\mathrm{HST}} \\sim \\mathcal{N}(0, D_n^{\\mathrm{HST}})`.",
                f"Specify `(D_n^{{\\mathrm{{HST}}}})_{{ac}} = \\kappa_a\\kappa_c Q_{{ac,n}}^* K_{{ac}}` across active sectors `a,c \\in \\{{{sec_str}\\}}`.",
            ),
            required_wls_assertions=("step08_2x2_hst_completion", "step08_langevin_phase_grouping"),
            wls_assertion_specs={
                "step08_2x2_hst_completion": "Compute `quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]]` for `Hmat = {{Hdd, Hdt}, {Hdt, Htt}}` and `uVec = {{uD}, {utau}}`, and assert equality with `(Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]`.",
                "step08_langevin_phase_grouping": "Verify multi-sector linear response phase grouping `sum_a Xhata*(Xnexta - Xna) - sum_a Xhata*Drifta - sum_a Xhata*zetaa == sum_a Xhata*(Xnexta - (Xna + Drifta + zetaa))` across all active sectors.",
            },
            required_lean_theorem=f"{clow}_step08_dual_hst_and_langevin_grouping",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def dot3 (N M : ℕ) (X Y : Param3) : ℝ := dot N X.p_w Y.p_w + dot M X.p_pi Y.p_pi + dot M X.p_mu Y.p_mu
theorem eq17_traj_2d_fourier_hst_completion_of_squares (Hdd Hdt Htt uD utau yD ytau : ℝ) (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
  let detH := Hdd * Htt - Hdt ^ 2; let aD := (Htt * uD - Hdt * utau) / detH; let atau := (-Hdt * uD + Hdd * utau) / detH
  (...) ∧ (...) ∧ (-(1 / 2) * (uD * aD + utau * atau) = -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
theorem eq19_post_hst_linear_response_phase_grouping (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3) :
  dot3 N M Xhat { p_w := fun j => Xnext.p_w j - Xn.p_w j, p_pi := fun j => Xnext.p_pi j - Xn.p_pi j, p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
  - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
  dot3 N M Xhat { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
                  p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
                  p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_step08_dual_hst_and_langevin_grouping` in `namespace {cid}Cert` proving 2D HST quadratic inversion and multi-sector Langevin phase grouping.",
            required_coq_theorem=f"{clow}_step08_dual_hst_and_langevin_grouping",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
   Definition dot3 (N M : nat) (X Y : Param3) : R.
   Theorem eq17_traj_2d_fourier_hst_completion_of_squares : forall Hdd Hdt Htt uD utau yD ytau, Hdd * Htt - Hdt ^ 2 <> 0 -> ...
   Theorem eq19_post_hst_linear_response_phase_grouping : forall N M Xn Xnext Xhat Drift xi_step, ... *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step08_dual_hst_and_langevin_grouping` combining `eq17_traj_2d_fourier_hst_completion_of_squares` and `eq19_post_hst_linear_response_phase_grouping`.",
        ),
        StepContract(
            step_index=9,
            step_code="Step09",
            slot_key="SLOT_STEP_09",
            title=f"Step 9: Action-Noise Completion of Squares, Tilted Wick Contractions & v_crit Pole ({cid})",
            math_objective=(
                "Integrate out Gaussian exploration noise \\xi \\sim \\mathcal{N}(0,1) analytically for p = 1 "
                "(\\E_\\xi[\\rho\\mid\\tau] = 1, \\E_\\xi[\\rho R\\mid\\tau] = 0) and p = 2 "
                "(requiring h = 2\\sigma_\\mu^2 - \\sigma_\\pi^2 > 0 and state-conditional variance v_s < v_{\\mathrm{crit}} = h/2), "
                "derive the tilted 2D Gaussian covariance \\tilde{C}, and evaluate bivariate Wick moments up to 4th order."
            ),
            structural_obligations=(
                "State `h = 2\\sigma_\\mu^2 - \\sigma_\\pi^2 > 0`, `v_{\\mathrm{crit}} = h/2`, `\\E_\\xi[\\rho\\mid\\tau]=1`, `\\E_\\xi[\\rho^2\\mid\\tau] = \\frac{\\sigma_\\mu^2}{\\sigma_\\pi\\sqrt{h}}\\exp(\\tau^2/h)` (or bounded mixture `\\rho \\le 1/\\varepsilon` if Behavior B).",
                "Write the tilted covariance denominators `h - 2C_{\\tau\\tau}` and degree-4 bivariate Wick identity `\\E_{\\tilde{\\mathcal{N}}}[\\Delta^2\\tau^2]`.",
            ),
            required_wls_assertions=("step09_p1_importance_mean", "step09_p2_importance_second_moment", "step09_wick_2d_deg4"),
            wls_assertion_specs={
                "step09_p1_importance_mean": "Verify `p=1` exponent completion of squares `-xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2) == -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2`.",
                "step09_p2_importance_second_moment": "Verify `p=2` exponent completion of squares with `h = 2*sigmu^2 - sigpi^2`: `-xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2)` equals `-(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h` (use `/. {sigpi^2 -> 2*sigmu^2 - h}`).",
                "step09_wick_2d_deg4": "Evaluate `WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt]` and assert equality with `(mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2`.",
            },
            required_lean_theorem=f"{clow}_step09_tilted_gaussian_and_wick_moments",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure BiStdNormal (Omega : Type*) where
  BSN_E : NormExpectation Omega
  BSN_Z1 : Omega → ℝ
  BSN_Z2 : Omega → ℝ
  -- standard normal moments up to order 4
theorem eq22_action_exponent_p2_completion_of_squares (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0) (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
  let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
  (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
  (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧ (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25)
theorem eq24_tilted_2d_gaussian_completion_of_squares (Cdd Cdt Ctt mD mtau h Delta tau : ℝ)
  (hdet : Cdd * Ctt - Cdt ^ 2 ≠ 0) (hh : h ≠ 0) (hden : h - 2 * Ctt ≠ 0) : ...
theorem eq25_wick_2d_gaussian_moments_1_to_4 {Omega : Type*} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : ℝ) :
  ... ∧ B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w) ^ 2) =
        (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_step09_tilted_gaussian_and_wick_moments` in `namespace {cid}Cert` proving `p=2` importance exponent completion of squares and 4th-order 2D Gaussian Wick contraction.",
            required_coq_theorem=f"{clow}_step09_tilted_gaussian_and_wick_moments",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
   Record BiStdNormal (Omega : Type) := mkBiSN { BSN_E : NormExpectation Omega; BSN_Z1 : Omega -> R; BSN_Z2 : Omega -> R; ... }.
   Theorem eq22_action_exponent_p2_completion_of_squares : forall sig_pi sig_mu tau xi, sig_pi <> 0 -> 2 * sig_mu^2 - sig_pi^2 <> 0 -> ...
   Theorem eq25_wick_2d_gaussian_moments_1_to_4 : forall {Omega : Type} (B2 : BiStdNormal Omega) mD mtau s_t a_d b_d, ... *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step09_tilted_gaussian_and_wick_moments` combining `eq22_action_exponent_p2_completion_of_squares` and `eq25_wick_2d_gaussian_moments_1_to_4`.",
        ),
        StepContract(
            step_index=10,
            step_code="Step10",
            slot_key="SLOT_STEP_10",
            title=f"Step 10: Closed Multi-Sector Macroscopic Dynamical & Noise Matrix Evolution Equations ({cid})",
            math_objective=(
                f"Synthesize the final closed Macroscopic Dynamical Evolution Equation and Macroscopic Noise Evolution Matrix Equation "
                f"across ALL active movable charge sectors a,b \\in \\{{{mov_str}\\}} (dimension D = {n_mov}S = {n_mov * 128} at S=128): "
                + (
                    "incorporate two-phase x S-state conditional Gaussian propagation (p_{\\sigma,n}(s), \\mu_{\\sigma,n}(s), W_{\\sigma,n}(s)) "
                    "under the B-step Markov forward-backward bridge P_\\mu^B, total-covariance assembly (\\bar{c}_n, V_{c,n}), "
                    if spec.sampling in ("M", "T")
                    else "incorporate two-phase zero-reward total-covariance decomposition V_{c,n} = p_{1,n} W_{1,n} + p_{0,n} p_{1,n} \\bar{c}_{1,n}\\bar{c}_{1,n}^\\top, "
                )
                + "Stein/nonlinear batch-B covariance evolution P_{n+1} = P_n + R_n + R_n^\\top + \\frac{1}{B}(Q_n^{(1)} - \\bar{b}_n\\bar{b}_n^\\top) + \\frac{B-1}{B}\\Sigma_{bb,n} "
                "= (I + A_n)P_n(I + A_n)^\\top + \\frac{1}{B}(Q_n^{(1)} - \\bar{b}_n\\bar{b}_n^\\top - A_n P_n A_n^\\top), "
                "and exact multi-sector high-dimensional Gram-Frobenius trace isometry \\|P_{ab,n}\\|_F^2 = \\tr(K_a V_{ab,n} K_b V_{ab,n}^\\top)."
            ),
            structural_obligations=(
                "Write BOTH the closed Macroscopic Dynamical Evolution Equation (`\\bar{c}_{n+1} = \\bar{c}_n + \\bar{b}_n` / per-state `\\mu_{\\sigma,n+1}(s)`) AND the closed Macroscopic Noise Evolution Matrix Equation (`V_{c,n+1}` and `P_{n+1}`).",
                "Preserve formal matrix symmetry (`^\\top`), `1/B` innovation vs `(B-1)/B` cross-step scaling, and two-phase / state-conditional total-covariance decomposition.",
                f"Explicitly index active sectors `a, b \\in \\{{{mov_str}\\}}` (total movable charge dimension `{n_mov}S`) in `\\|P_{{ab,n}}\\|_F^2 = \\tr(K_a V_{{ab,n}} K_b V_{{ab,n}}^\\top)`.",
            ) + extra_oblig,
            required_wls_assertions=(
                "step10_batch_B_noise_equivalence",
                "step10_noise_matrix_symmetry",
                "step10_online_B1_reduction",
                "step10_total_covariance_law",
                "step10_gram_frobenius_isometry",
            ),
            wls_assertion_specs={
                "step10_batch_B_noise_equivalence": "For symmetric `Pmat`, general asymmetric `Amat`, symmetric `Q1mat`, and `bbT`, assert `Simplify[PnextForm1 - PnextForm2] == 0` where `PnextForm1 = Pmat + Dot[Pmat, Transpose[Amat]] + Dot[Amat, Transpose[Pmat]] + (1/Bbatch)*(Q1mat - bbT) + ((Bbatch - 1)/Bbatch)*Dot[Amat, Pmat, Transpose[Amat]]` and `PnextForm2 = Dot[Imat + Amat, Pmat, Transpose[Imat + Amat]] + (1/Bbatch)*(Q1mat - bbT - Dot[Amat, Pmat, Transpose[Amat]])`.",
                "step10_noise_matrix_symmetry": "Prove formal matrix symmetry of the evolved noise matrix: assert `Simplify[Transpose[PnextForm2] - PnextForm2] == 0` for asymmetric `Amat = {{a11, a12}, {a21, a22}}`!",
                "step10_online_B1_reduction": "Verify boundary limit `Bbatch -> 1`: assert `Simplify[(PnextForm2 /. {Bbatch -> 1}) - (Pmat + Dot[Pmat, Transpose[Amat]] + Dot[Amat, Pmat] + Q1mat - bbT)] == 0`.",
                "step10_total_covariance_law": "Verify two-phase / state-conditional law of total covariance `p0*(W0 + (m0 - cbar)^2) + p1*(W1 + (m1 - cbar)^2) == p0*(W0 + m0^2) + p1*(W1 + m1^2) - cbar^2` under `p1 = 1 - p0` and `cbar = p0*m0 + p1*m1`.",
                "step10_gram_frobenius_isometry": "Verify rectangular multi-sector Gram-Frobenius trace isometry `Pab = Dot[Transpose[PhiM], Vab, PsiM]; AssertZero[..., Simplify[Tr[Dot[Pab, Transpose[Pab]]] - Tr[Dot[Dot[PhiM, Transpose[PhiM]], Vab, Dot[PsiM, Transpose[PsiM]], Transpose[Vab]]]]]`.",
            },
            required_lean_theorem=f"{clow}_step10_closed_macro_evolution_and_symmetry",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def mat_add (A B_m : Mat) : Mat := fun i j => A i j + B_m i j
def mat_trans (A : Mat) : Mat := fun i j => A j i
def mat_id : Mat := kronecker_nat
def mat_outer (u v : Vec) : Mat := fun i j => u i * v j
def mat_mul (D : ℕ) (A B_m : Mat) : Mat := fun i k => sumN D (fun j => A i j * B_m j k)
theorem eq30_macroscopic_noise_covariance_evolution_equivalence (D B : ℕ) (P A Q1 : Mat) (bbar : Vec) (i k : ℕ)
  (hB : 0 < B) (hi : i < D) (hk : k < D) (hsym : ∀ r s, r < D → s < D → P r s = P s r) :
  let B_r := (B : ℝ); let R_mat := mat_mul D P (mat_trans A); let APA := mat_mul D (mat_mul D A P) (mat_trans A)
  let bbT := mat_outer bbar bbar; let I_p_A := mat_add mat_id A; let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
  (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
  (B = 1 → mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
   P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)
theorem eq34_two_phase_state_conditional_total_covariance (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat) (i k : ℕ)
  (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1) :
  let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
  sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
  sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))
def acc_prefix : ℕ → (ℕ → Vec) → ℕ → ℝ
theorem eq37_markov_intra_batch_forward_backward_bridge_identity (B : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i j : ℕ) :
  let C_B := acc_prefix B h_step
  (c_start i + C_B i) * (c_start j + C_B j) =
  c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
  sumN B (fun k => acc_prefix k h_step i * h_step k j + h_step k i * acc_prefix k h_step j + h_step k i * h_step k j)
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step10_closed_macro_evolution_and_symmetry` in `namespace {cid}Cert` proving: "
                "(1) Batch-B macroscopic noise covariance equivalence (`eq30`), "
                "(2) Two-phase state-conditional law of total covariance (`eq34`), and "
                "(3) Intra-batch B-step Markov bridge quadratic telescoping (`eq37`)."
            ),
            required_coq_theorem=f"{clow}_step10_closed_macro_evolution_and_symmetry",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq30_macroscopic_noise_covariance_evolution_equivalence :
     forall D B P A Q1 bbar i k, (0 < B)%nat -> (i < D)%nat -> (k < D)%nat -> (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) -> ...
   Theorem eq32_highdim_frobenius_gram_isometry :
     forall S_cnt N inv_N Phi M1 M2, frob_inner N (span_cov S_cnt N inv_N Phi M1) (span_cov S_cnt N inv_N Phi M2) = ...
   Theorem eq34_two_phase_state_conditional_total_covariance :
     forall S_cnt p0 p1 mu0 mu1 W0 W1 i k, sumN S_cnt (fun s => p0 s + p1 s) = 1 -> ...
   Theorem eq37_markov_intra_batch_forward_backward_bridge_identity :
     forall B c_start h_step i j, ... *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step10_closed_macro_evolution_and_symmetry` combining `eq30_macroscopic_noise_covariance_evolution_equivalence`, "
                "`eq34_two_phase_state_conditional_total_covariance`, `eq37_markov_intra_batch_forward_backward_bridge_identity`, "
                "and `eq32_highdim_frobenius_gram_isometry`."
            ),
        ),
    ]


# =============================================================================
# Route B: 11-Step Non-Gaussian Single-Site Functional Annealed/Quenched DMFT
# =============================================================================

def _build_ngq_11_step_contracts(spec: RLConfigSpec) -> List[StepContract]:
    cid = spec.config_id
    clow = cid.lower()
    kc_s = kc_latex(spec)
    ka_s = ka_latex(spec)
    sec_str = active_sector_latex_list(spec)

    return [
        StepContract(
            step_index=1,
            step_code="Step01",
            slot_key="SLOT_STEP_01",
            title=f"Step 1: Continuing Markov + Emphatic Trace Path FGF Z[J] & Mass Conservation ({cid})",
            math_objective=f"Construct the path-space MSRJD Field Generating Functional Z[J] across active sectors ({sec_str}) over the coupled Markov chain and Kesten emphatic trace recursion F_{{n,b+1}} = i(s'_{{n,b}}) + \\gamma\\rho_{{n,b}}F_{{n,b}}, proving Markov mass conservation and Z[0] = 1.",
            structural_obligations=(
                f"Include sources for all active sectors ({sec_str}) in `Z[J]` and state `Z[0] = 1`.",
                "State Markov marginal mass conservation `\\sum_{s'} \\sum_s p_t(s) P_\\mu(s'|s) = 1` and trace recursion `F_{n,b+1} = i(s'_{n,b}) + \\gamma\\rho_{n,b}F_{n,b}`.",
            ),
            required_wls_assertions=("ngq_step01_markov_mass_conservation", "ngq_step01_fgf_zero_norm"),
            wls_assertion_specs={
                "ngq_step01_markov_mass_conservation": "Verify 2-state general row-stochastic Markov step `pNext0 = p0*p00 + p1*(1 - p11); pNext1 = p0*(1 - p00) + p1*p11` conserves total mass `(pNext0 + pNext1) - (p0 + p1) == 0`.",
                "ngq_step01_fgf_zero_norm": "Define symbolic source exponential `Exp[Jw*wn + Jpi*thpin + Jmu*thmun] /. {Jw -> 0, Jpi -> 0, Jmu -> 0}` and assert `Z0 - 1 == 0`.",
            },
            required_lean_theorem=f"{clow}_ngq_step01_markov_trace_fgf",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def zero_sources : ℕ → Param3
def FGF_Z {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param3) (J : ℕ → Param3) : ComplexVal
theorem eq05_fgf_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param3) : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step01_markov_trace_fgf` in `namespace {cid}Cert` proving Markov marginal mass conservation and `eq05_fgf_zero_source_normalization`.",
            required_coq_theorem=f"{clow}_ngq_step01_markov_trace_fgf",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
   From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
   Theorem v0032_eq00_markov_marginal_mass_conservation : forall S_cnt p_cur P_mu,
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur. *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step01_markov_trace_fgf` proving Markov mass conservation and `FGF_Z = mkC 1 0`.",
        ),
        StepContract(
            step_index=2,
            step_code="Step02",
            slot_key="SLOT_STEP_02",
            title=f"Step 2: Multi-Constraint Dirac Delta Embedding with Emphatic Followon Trace ({cid})",
            math_objective=f"Embed active vector updates ({sec_str}) and scalar trajectory constraints (F_{{n,b+1}}, \\Delta_{{n,b}}, \\tau_{{n,b}}) via Dirac deltas, factoring F_{{n,b}}^w = {kc_s} G_{{n,b}}^w and F_{{n,b}}^\\pi = {ka_s} G_{{n,b}}^\\pi.",
            structural_obligations=("Include `\\delta(F_{n,b+1} - i(s'_{n,b}) - \\gamma\\rho_{n,b}F_{n,b})` and exact `(k_c, k_a)` force factorization.",),
            required_wls_assertions=("ngq_step02_trace_force_factorization", "ngq_step02_kesten_recursion_step"),
            wls_assertion_specs={
                "ngq_step02_trace_force_factorization": "Verify trace-modulated critic/actor force factorization against unmodulated base forces `Gw = rho*Delta`, `Gpi = rho*Delta*Ract/sigpi^2`.",
                "ngq_step02_kesten_recursion_step": "Verify Kesten second-moment step `(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2) == 0`.",
            },
            required_lean_theorem=f"{clow}_ngq_step02_dirac_and_kesten_step",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def dirac_eval {Y : Type*} (target : Y) (G : Y → ℝ) : ℝ := G target
theorem eq39_kesten_emphatic_trace_step_and_supercritical_l2 (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : ℝ) :
  ((i_t + gamma * rho * F) ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧ ...
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step02_dirac_and_kesten_step` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step02_dirac_and_kesten_step",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq39_kesten_emphatic_trace_step_and_supercritical_l2 : forall i_t gamma rho F c_i c_j u_i u_j v_i v_j tau, ... *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step02_dirac_and_kesten_step`.",
        ),
        StepContract(
            step_index=3,
            step_code="Step03",
            slot_key="SLOT_STEP_03",
            title=f"Step 3: Multi-Step Fourier Split with Explicit Trace Conjugate Field ({cid})",
            math_objective="Expand all Dirac constraints including \\hat{F}_{n,b}(F_{n,b+1} - i(s'_{n,b}) - \\gamma\\rho_{n,b}F_{n,b}) into feature-independent kinematic action plus linear random-feature currents \\mathcal{J}_{n,b}.",
            structural_obligations=("Include `\\hat{F}_{n,b}` in `\\mathcal{S}_{\\mathrm{Fourier}}^{\\mathrm{NGQ}}` and linear currents `\\mathcal{J}_{n,b}^\\phi, \\mathcal{J}_{n,b}^{\\phi'}, \\mathcal{J}_{n,b}^\\psi`.",),
            required_wls_assertions=("ngq_step03_fourier_trace_split",),
            wls_assertion_specs={"ngq_step03_fourier_trace_split": "Verify exact polynomial split `StotLHS - (SkinNGQ + SfeatNGQ) == 0` including `Fhat*(Fnext - inext - gamma*rho*Ftr)`."},
            required_lean_theorem=f"{clow}_ngq_step03_fourier_trace_split",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq07b_multi_iteration_fourier_split (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ) (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
  (X_path Xhat_path J_path : ℕ → Param3) (aux_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ) : ...
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step03_fourier_trace_split` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step03_fourier_trace_split",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
   Theorem v0032_eq07_multi_step_fourier_split : ... *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step03_fourier_trace_split`.",
        ),
        StepContract(
            step_index=4,
            step_code="Step04",
            slot_key="SLOT_STEP_04",
            title=f"Step 4: Conditional Disorder/Feature Gaussian Average Given Trace Path ({cid})",
            math_objective="Integrate out random features (\\Phi, \\Psi) conditioned on \\{F_{n,b}\\} to derive \\mathcal{S}_{\\mathrm{GA}}^{\\mathrm{NGQ}} and K^*(s,s').",
            structural_obligations=("Include conditional expectation given `\\{F_{n,b}\\}`, `K^*(s,s')`, and `\\mathcal{S}_{\\mathrm{GA}}^{\\mathrm{NGQ}}`.",),
            required_wls_assertions=("ngq_step04_trace_modulated_36terms",),
            wls_assertion_specs={"ngq_step04_trace_modulated_36terms": "Write `ScompactNG` and explicit bilinear expansion `SexplicitNG` (NOT `Expand[ScompactNG]`) and assert `Simplify[ScompactNG - SexplicitNG] == 0`."},
            required_lean_theorem=f"{clow}_ngq_step04_trace_36_term_expansion",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq10_post_feature_average_36_term_expansion (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) ...
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step04_trace_36_term_expansion` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step04_trace_36_term_expansion",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction. *)""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step04_trace_36_term_expansion`.",
        ),
        StepContract(
            step_index=5,
            step_code="Step05",
            slot_key="SLOT_STEP_05",
            title=f"Step 5: Trace-Modulated Collective Order Parameters (H, U, Q) ({cid})",
            math_objective="Define all collective order parameters (H, U, Q) absorbing quadratic trace factors (k_c)^2, k_c k_a, (k_a)^2.",
            structural_obligations=("Include `H_`, `U_`, and quadratic trace-weighted `Q_{ww,n}, Q_{\\pi\\pi,n}, Q_{w\\pi,n}`.",),
            required_wls_assertions=("ngq_step05_trace_Q_order_params",),
            wls_assertion_specs={"ngq_step05_trace_Q_order_params": "Verify quadratic trace factor grouping in `Qww, Qpp, Qwp`."},
            required_lean_theorem=f"{clow}_ngq_step05_trace_Q_parameters",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER,
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step05_trace_Q_parameters` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step05_trace_Q_parameters",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER,
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step05_trace_Q_parameters`.",
        ),
        StepContract(
            step_index=6,
            step_code="Step06",
            slot_key="SLOT_STEP_06",
            title=f"Step 6: Weighted Three-Part Macroscopic Action Split ({cid})",
            math_objective="Introduce conjugate multipliers \\Lambda and prove exact cancellation \\mathcal{S}_{\\mathrm{pair}} + \\mathcal{S}_{\\mathrm{AC}} + \\sum_b \\mathcal{S}_{\\mathrm{traj},b} = \\sum_b \\mathcal{S}_{\\mathrm{GA},b}^{\\mathrm{NGQ}}.",
            structural_obligations=("Include `\\mathcal{S}_{\\mathrm{pair}}`, `\\mathcal{S}_{\\mathrm{AC}}`, `\\mathcal{S}_{\\mathrm{traj},b}`, and `\\Lambda`.",),
            required_wls_assertions=("ngq_step06_weighted_three_part_split",),
            wls_assertion_specs={"ngq_step06_weighted_three_part_split": "Verify `(Spair + SAC + Straj) - SGA == 0`."},
            required_lean_theorem=f"{clow}_ngq_step06_weighted_macro_split",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq12_macro_action_three_part_split ...""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step06_weighted_macro_split` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step06_weighted_macro_split",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction. *)""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step06_weighted_macro_split`.",
        ),
        StepContract(
            step_index=7,
            step_code="Step07",
            slot_key="SLOT_STEP_07",
            title=f"Step 7: Causal MSRJD Stationarity & Kernel-Span Charge-Trace Subspace Projection ({cid})",
            math_objective="Prove \\mathcal{S}_{\\mathrm{pair}}^* = 0 and exact projection onto augmented charge-trace coordinates z_n = (c_{w,n}, c_{\\pi,n}, ..., F_{n,1}).",
            structural_obligations=("Prove `\\mathcal{S}_{\\mathrm{pair}}^* = 0` and `V_{w,n} = K_\\phi c_{w,n}, m_{\\pi,n} = K_\\psi c_{\\pi,n}`.",),
            required_wls_assertions=("ngq_step07_kernel_span_projection",),
            wls_assertion_specs={"ngq_step07_kernel_span_projection": "Verify 2x2 matrix kernel-span projection `VwLHS - Dot[Kphi, cwVec] == 0`."},
            required_lean_theorem=f"{clow}_ngq_step07_kernel_span_projection",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def gram_from_Phi (N : ℕ) (inv_N : ℝ) (Phi : Mat) : Mat := fun s t => inv_N * sumN N (fun j => Phi s j * Phi t j)""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step07_kernel_span_projection` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step07_kernel_span_projection",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER,
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step07_kernel_span_projection`.",
        ),
        StepContract(
            step_index=8,
            step_code="Step08",
            slot_key="SLOT_STEP_08",
            title=f"Step 8: Conditional HST & Non-Gaussian Single-Site Functional Measure Pushforward ({cid})",
            math_objective="Derive the Single-Site Functional Measure Pushforward \\nu_{n+1} = \\mathcal{T}_B^* \\nu_n conserving probability mass and moments under Kesten heavy tails.",
            structural_obligations=("Include `\\nu_{n+1} = \\mathcal{T}_B^*\\nu_n` and `\\sum_{q=1}^Q w_{n,q} = 1`.",),
            required_wls_assertions=("ngq_step08_conditional_hst", "ngq_step08_functional_pushforward_mass"),
            wls_assertion_specs={
                "ngq_step08_conditional_hst": "Verify 2x2 conditional HST inverse quadratic form.",
                "ngq_step08_functional_pushforward_mass": "Verify state-partitioned particle mass conservation.",
            },
            required_lean_theorem=f"{clow}_ngq_step08_functional_measure_pushforward",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq17_traj_2d_fourier_hst_completion_of_squares ...""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step08_functional_measure_pushforward` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step08_functional_measure_pushforward",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step07_08_Saddle_Causality_HST. *)""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step08_functional_measure_pushforward`.",
        ),
        StepContract(
            step_index=9,
            step_code="Step09",
            slot_key="SLOT_STEP_09",
            title=f"Step 9: Compact-Support Log-Importance Completion of Squares & Pole Elimination ({cid})",
            math_objective="Complete the square in \\ln\\rho(\\tau,\\xi) when \\sigma_\\mu > \\sigma_\\pi to prove uniform boundedness on compact support |\\tau| \\le B_\\tau.",
            structural_obligations=("Write completed-square `\\ln\\rho(\\tau,\\xi)` and uniform upper bound in `B_\\tau`.",),
            required_wls_assertions=("ngq_step09_general_log_rho_square", "ngq_step09_canonical_9_32_identity"),
            wls_assertion_specs={
                "ngq_step09_general_log_rho_square": "Verify general log-rho completion of squares.",
                "ngq_step09_canonical_9_32_identity": "Verify canonical `sigma_pi=4/5, sigma_mu=1` completion `(1/2)*xi^2 - (25/32)*(xi+tau)^2 == -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2`.",
            },
            required_lean_theorem=f"{clow}_ngq_step09_compact_measure_pole_elimination",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER,
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step09_compact_measure_pole_elimination` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step09_compact_measure_pole_elimination",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER,
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step09_compact_measure_pole_elimination`.",
        ),
        StepContract(
            step_index=10,
            step_code="Step10",
            slot_key="SLOT_STEP_10",
            title=f"Step 10: Non-Gaussian Fréchet Functional Mean & Symmetric Covariance Evolution ({cid})",
            math_objective="Derive exact Fréchet mean evolution \\bar{z}_{n+1} = \\bar{z}_n + \\overline{\\Delta z}_n and symmetric covariance evolution M_{n+1} = \\Sigma_{zz,n} + C_{n,\\mathrm{ng}} + C_{n,\\mathrm{ng}}^\\top + \\Sigma_{\\Delta\\Delta,n}.",
            structural_obligations=("Include both `\\bar{z}_{n+1}` and `M_{n+1}` with explicit `C_{n,\\mathrm{ng}}^\\top` symmetry.",),
            required_wls_assertions=("ngq_step10_frechet_mean_evolution", "ngq_step10_frechet_cov_evolution"),
            wls_assertion_specs={
                "ngq_step10_frechet_mean_evolution": "Verify weighted particle mean additivity.",
                "ngq_step10_frechet_cov_evolution": "Verify 4-term Fréchet covariance expansion `SigZZ + Cng + CngT + SigDD`.",
            },
            required_lean_theorem=f"{clow}_ngq_step10_frechet_covariance_evolution",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER,
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step10_frechet_covariance_evolution` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step10_frechet_covariance_evolution",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER,
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step10_frechet_covariance_evolution`.",
        ),
        StepContract(
            step_index=11,
            step_code="Step11",
            slot_key="SLOT_STEP_11",
            title=f"Step 11: Cramér Quenched Extreme-Value Operator, T_max Horizon & Gram-Frobenius Isometry ({cid})",
            math_objective="Apply finite-ensemble R Cramér quenched damping weights w_{n,q}^{(R)} up to/beyond T_{\\max}(R) = \\ln R / I(v_2), Bessel-corrected quenched noise matrix M_n^{(R)}, and multi-sector Gram-Frobenius trace isometry.",
            structural_obligations=("Include `T_{\\max}(R) = \\frac{\\ln R}{I(v_2)}`, `M_n^{(R)}`, and `\\tr(K_a M_{ab,n}^{(1)} K_b (M_{ab,n}^{(2)})^\\top)`.",),
            required_wls_assertions=("ngq_step11_cramer_weight_norm", "ngq_step11_rect_gram_frobenius_isometry"),
            wls_assertion_specs={
                "ngq_step11_cramer_weight_norm": "Verify normalized Cramér weights sum to 1.",
                "ngq_step11_rect_gram_frobenius_isometry": "Verify rectangular Gram-Frobenius trace identity `Tr[P1 . P2^T] == Tr[Kphi . M1 . Kpsi . M2^T]`.",
            },
            required_lean_theorem=f"{clow}_ngq_step11_cramer_quenched_and_gram_isometry",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER,
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step11_cramer_quenched_and_gram_isometry` in `namespace {cid}Cert`.",
            required_coq_theorem=f"{clow}_ngq_step11_cramer_quenched_and_gram_isometry",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0032DMFT Require Import V0032_Step07_10_Saddle_Wick_ClosedEvolution.
   Theorem v0032_eq32_rect_frobenius_gram_isometry : forall S_cnt N inv_N Phi Psi M1 M2, ... *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step11_cramer_quenched_and_gram_isometry`.",
        ),
    ]
