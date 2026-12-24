r"""
Configuration-Aware Mathematical, Wolfram (.wls), Lean 4, Coq 8.20, and LaTeX Formula-Slot
Contracts & Precompiled Foundation API Signature Headers for All 1,584 Deadly-Triad RL
Configurations (`V0001`-`V1584`).

Design Principles (v4.0 — Rigorous Ground-Truth Aligned & Falsifiable Contract Architecture):
  1. ZERO Pre-Baked Answer Spoon-Feeding: Contracts specify mathematical objectives,
     multi-sector structural obligations, Wolfram `AssertZero` verification specs, and
     precompiled Lean 4 / Coq 8.20 Foundation API type signatures (`.h`-style declarations
     without target proof bodies), so every stateless agent must genuinely derive and prove
     its step!
  2. Strict CUDA Source Alignment (`train_kernels.cu` & `model.cuh`):
     - Behavior `A`: Frozen baseline Gaussian `mu_0 = N(m_{mu,0}(s), sigma_mu^2)` with
       `m_{mu,0}(s) = b_mu + (theta_0^mu)^T psi(s)/sqrt(M)` (`b_mu = 0.3`), unbounded Gaussian
       importance ratio, second-moment threshold `h = 2*sigma_mu^2 - sigma_pi^2`, `v_crit = h/2`.
     - Behavior `B`: Dynamic `varepsilon`-mixture policy `mu_n(a|s) = (1-varepsilon)*pi_n(a|s) + varepsilon*mu_0(a|s)`
       (`varepsilon = 0.25`), retaining variance-ratio prefactor `sigma_mu/sigma_pi`, exact tight
       upper bound `0 < rho_{n,b} <= 1/(1 - varepsilon) = 4/3` (ZERO `exp(tau^2/h)` pole, ZERO `1/varepsilon = 4`!),
       and dynamic per-step updates of `P_{mu_n} = (1-varepsilon)*P_{pi_n} + varepsilon*P_{mu_0}`,
       stationary `q_{mu_n}`, `exact` occupancy `f_n^*(s)`, and interest `i_n(s)`.
     - Multi-Sector Fidelity: `Param3` for 3-sector configs, `Param4` for 4-sector configs
       (`learned` with `eta` or `G2/TC` with `y`), and `Param5` for 5-sector configs (`G2/TC + learned`).
     - Explicit Dual Core Final Landing: Final step (`Step10` Gaussian / `Step11` NGQ) explicitly
       lands on (I) Closed Macroscopic Dynamical Evolution Equation (`\bar{X}_{n+1}^{\mathrm{macro}}`)
       and (II) Microscopic Noise Covariance Matrix Evolution Equation (`P_{n+1}^{\mathrm{macro}}`).
"""
from __future__ import annotations

from dataclasses import dataclass, replace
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
        "exact": r"f_n^*(s_{n,b})",
        "trace": r"F_{n,b}",
        "learned": r"f_{\eta,n}(s_{n,b})",
    }[spec.kc]


def ka_latex(spec: RLConfigSpec) -> str:
    return {
        "unit": "1",
        "fixed": r"k_0(s_{n,b})",
        "exact": r"f_n^*(s_{n,b})",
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


def policy_fields_latex(spec: RLConfigSpec) -> str:
    target = r"b_{\pi,n} + " if spec.behavior == "D" else ""
    behavior = {"T": r"(1-\eta_\mu)^n b_\mu", "D": r"b_{\mu,n}"}.get(spec.behavior, r"b_\mu")
    return (
        rf"m_{{\pi,n}}(s) = {target}(\theta_n^\pi)^\top\psi(s)/\sqrt{{M}}, "
        rf"m_{{\mu,n}}(s) = {behavior} + (\theta_n^\mu)^\top\psi(s)/\sqrt{{M}}"
    )


def _policy_charge_projection(spec: RLConfigSpec) -> str:
    if spec.behavior == "D":
        return (
            r"m_{\pi,n} = b_{\pi,n}\mathbf{1} + K_\psi c_{\pi,n}, "
            r"m_{\mu,n} = b_{\mu,n}\mathbf{1} + K_\psi c_{\mu,n}, "
            r"c_{\pi,n}, c_{\mu,n} \in \mathbb{R}^S"
        )
    return r"m_{\pi,n} = K_\psi c_{\pi,n}"


_D_COUPLING = (
    r"Behavior D uses the same pre-update pair for both policies throughout batch n. "
    r"Apply the deterministic map with rows (1-\eta_\pi\lambda, \eta_\pi\lambda) and "
    r"(\eta_\mu, 1-\eta_\mu) once per outer step to both the policy parameter pair and "
    r"the offsets (b_{\pi,n}, b_{\mu,n}) starting from (0,b_\mu), where b_\mu=\delta_m. "
    r"Only the reference uses \delta_m^{\mathrm{ref}}=0.3 by definition. Use each cell's "
    r"\delta_m throughout the experiment. Add the batch score increment "
    r"to the target only, outside this map. The behavior has no per-sample stochastic force. "
    r"Preserve this timing in the charge dynamics and covariance propagation. "
    r"The action law is a single tracking Gaussian and "
    r"\rho=(\sigma_\mu/\sigma_\pi)\exp[-R^2/(2\sigma_\pi^2)+(R-\tau)^2/(2\sigma_\mu^2)]."
)


_FEATURE_GRAM = (
    r"For z=\phi,\psi the code row is z(s)/\sqrt{N_z}, so K_z(s,t)=z(s)^\top z(t)/N_z. "
    r"The constant and x columns are deterministic. Only G and K have limit K^*(s,t)=1+x_s x_t+\delta_{st}. "
    r"Write the labels G,K next to the limit, and H,S next to the role-specific Gram in the equations. "
    r"State the Gaussian characteristic identity for an auxiliary "
    r"DMFT field with covariance K_z. Do not identify a finite random feature table with that centered field. "
    r"Keep the source convention and Fourier factor i consistent with Step03. "
    r"Fix all local fields before collecting the currents. Count each auxiliary constraint once, "
    r"including separate all-state constraints when present. Sum over all ordered visit pairs."
)


_FORCE_MOMENTS = (
    r"Group the Step04 exponent at fixed fields, separately for each role z. For p=(n,b), "
    r"write the current multiplying i*g_z(s) as J_p(s)=sum_i alpha_{pi}(s)X_i+sum_a beta_{pa}(s)Xhat_a. "
    r"Indices i,a include sector and outer time in a consistent order. Keep Step04 signs, widths and "
    r"batch scales exactly once. Include any separate all-state constraints as additional slots. "
    r"Define H_{ij}=X_i dot X_j, U_{ai}=Xhat_a dot X_i, D_{ac}=Xhat_a dot Xhat_c. "
    r"For u,v in {alpha,beta} let C_p^{uv}=sum_{p',s,t}u_p(s)K_z(s,t)v_{p'}(t)^T "
    r"over the full path. Set Q^{path}_{ac}=(1/B)sum_p C_p^{beta beta}(a,c). "
    r"The grouped exponent is -sum_p(H:C_p^{alpha alpha}/2+U:C_p^{beta alpha})-B*Q^{path}:D/2 "
    r"per role, where : sums corresponding entries. "
    r"Distinguish Q^{path} from same-sample force products Q^{(1)} and full batch moments "
    r"(including distinct sample pairs). Independent feature fields do not imply independent forces. "
    r"A force cross block Q_{ac}(s,t) has partner Q_{ca}(t,s). Never symmetrize an individual cross block. "
    r"The learned update, if active, uses the successor feature in both orientations of every block. "
    r"Keep deterministic tracking out of per-sample forces."
)


_FEATURE_PROOF = (
    "Given the scalar normal characteristic function, prove the ordered expansion in the main theorem. "
    "For each role L is the matrix of normalized rows on P path slots and J holds the signed currents. "
    "Use eq08 on each column J[:,j], then sumN_comm to derive "
    "-sum_{j,k}(sum_p L[p,k]*J[p,j])^2/2 = -sum_{p,q} K[p,q]*dot(W,J[p],J[q])/2, K=L*L^T. "
    "Keep the two widths W=N,M independent. Six slots give the 36 ordered terms. Additional active "
    "fields enter through their own slots. The Param3 identity alone omits these. "
    "For L=[1,x,residual] separate 1+x[p]x[q] from the residual Gram."
)


def _force_proof(spec: RLConfigSpec) -> str:
    goal = (
        "Prove three conjuncts in the main theorem. First, for one role and arbitrary numbers of "
        "state slots and sector-time indices, expand sum_{p,q} K[p,q] dot(W,J[p],J[q]) with "
        "J=alpha*X+beta*Xhat. Use sumN_comm and K symmetry to derive the H, 2U, B*Q^{path}:D terms. "
        "Second, for arbitrary force coordinates F,G and B>0 show that the product of their batch "
        "means is sum_{b,c} F[b]*G[c]/B^2, including distinct draws. Third, use sumN_ext to prove "
        "the same-sample multiplier products kc[b]^2, kc[b]*ka[b], ka[b]^2 and the reverse cross "
        f"product with the configured kc={spec.kc}, ka={spec.ka}. Retain all active sector terms."
    )
    if spec.has_learned_eta:
        goal += (
            " Expand the learned square and both ordered mixed products using "
            "i[next]+gamma*rho*f[current]-f[next] at each visit as in eq38."
        )
    if spec.behavior == "D":
        goal += " The tracking map has zero per-sample behavior force in both orientations."
    return goal


def build_micro_operator_specification(spec: RLConfigSpec) -> Dict[str, str]:
    """
    Provides exact algorithmic operator semantics (matching `catalog.py`, `model.cuh`, & `train_kernels.cu`)
    WITHOUT handing Agent00 pre-written LaTeX strings.
    """
    dyn_q_tag = "q_{\\mu_n}" if spec.behavior in ("B", "T", "D") else "q_\\mu"
    dyn_i_tag = "i_n" if spec.behavior in ("B", "T", "D") else "i"
    obj_desc = (
        f"Objective J: deployment start law p_0(s) = 1/S (uniform over S=128 states); "
        f"state interest function {dyn_i_tag}(s) = (1 - gamma) * p_0(s) / {dyn_q_tag}(s)."
        if spec.objective == "J"
        else f"Objective B: stationary behavior start law {dyn_q_tag}(s); state interest function {dyn_i_tag}(s) = 1 - gamma."
    )
    solver_desc = {
        "TD": (
            "Solver TD (1-step off-policy TD(0)): Critic update M1 accumulates "
            "(eta_w / (B * sqrt(N))) * sum_{b=1}^B k_c * rho_{n,b} * Delta_{n,b} * phi(s_{n,b}) "
            "(simplify k_c -> 1 directly when kc='unit' without writing abstract k_c); "
            "Target actor update M2 MUST include explicit 1/sigma_pi^2 score scaling: "
            "(eta_pi / (B * sqrt(M))) * sum_{b=1}^B k_a * rho_{n,b} * Delta_{n,b} * (R_{n,b} / sigma_pi^2) * psi(s_{n,b}) "
            "(simplify k_a -> 1 directly when ka='unit'); NO auxiliary fast-timescale vector y_n."
        ),
        "G2": (
            "Solver G2 (GTD2): Critic update M1 accumulates (eta_w / (B * sqrt(N))) * sum_{b=1}^B k_c * rho_{n,b} * "
            "(phi(s_{n,b}) - gamma * phi(s'_{n,b})) * (y_n^T phi(s_{n,b}) / sqrt(N)); Target actor M2 MUST include "
            "explicit 1/sigma_pi^2 score scaling and 1/sqrt(M); include auxiliary equation y_{n+1} = y_n + "
            "(eta_y / (B * sqrt(N))) * sum_{b=1}^B k_c * (rho_{n,b} * Delta_{n,b} - y_n^T phi(s_{n,b}) / sqrt(N)) * phi(s_{n,b})."
        ),
        "TC": (
            "Solver TC (TDC): Critic update M1 accumulates (eta_w / (B * sqrt(N))) * sum_{b=1}^B k_c * rho_{n,b} * "
            "(Delta_{n,b} * phi(s_{n,b}) - gamma * phi(s'_{n,b}) * (y_n^T phi(s_{n,b}) / sqrt(N))); Target actor M2 MUST "
            "include explicit 1/sigma_pi^2 score scaling and 1/sqrt(M); include auxiliary equation y_{n+1} = y_n + "
            "(eta_y / (B * sqrt(N))) * sum_{b=1}^B k_c * (rho_{n,b} * Delta_{n,b} - y_n^T phi(s_{n,b}) / sqrt(N)) * phi(s_{n,b})."
        ),
    }[spec.solver]
    beh_desc = {
        "A": (
            "Behavior A (Frozen Gaussian exploration): target mean field m_{pi,n}(s) = (theta_n^pi)^T psi(s) / sqrt(M) "
            "and baseline behavior mean field MUST explicitly include baseline offset b_mu (= 0.3 canonical): "
            "m_{mu,n}(s) = b_mu + (theta_n^mu)^T psi(s) / sqrt(M), with frozen theta_{n+1}^mu = theta_n^mu (eta_mu = 0). "
            "Action draw a_{n,b} = m_{mu,n}(s_{n,b}) + sigma_mu * xi_{n,b} (xi_{n,b} ~ N(0,1)). "
            "UNIQUE SIGN CONVENTION: tau_{n,b} = m_{mu,n}(s_{n,b}) - m_{pi,n}(s_{n,b}) and target residual "
            "R_{n,b} = a_{n,b} - m_{pi,n}(s_{n,b}) = tau_{n,b} + sigma_mu * xi_{n,b}. "
            "Unbounded Gaussian importance ratio rho_{n,b} = (sigma_mu / sigma_pi) * exp(-R_{n,b}^2 / (2 * sigma_pi^2) + xi_{n,b}^2 / 2)."
        ),
        "B": (
            "Behavior B (Bounded varepsilon-mixture exploration, train_kernels.cu:161-168 & 218-246, varepsilon = 0.25 = 1/4): "
            "mu_n(a|s) = (1 - varepsilon) * pi_n(a|s) + varepsilon * mu_0(a|s), where pi_n(a|s) = N(a; m_{pi,n}(s), sigma_pi^2) "
            "with m_{pi,n}(s) = (theta_n^pi)^T psi(s) / sqrt(M), and baseline mu_0(a|s) = N(a; m_{mu,n}(s), sigma_mu^2) MUST "
            "explicitly include baseline offset b_mu (= 0.3 canonical): m_{mu,n}(s) = b_mu + (theta_n^mu)^T psi(s) / sqrt(M) "
            "with frozen baseline vector theta_{n+1}^mu = theta_n^mu (eta_mu = 0). "
            "Action mixture draw: a_{n,b} ~ mu_n(.|s_{n,b}) draws from N(m_{pi,n}, sigma_pi^2) w.p. (1 - varepsilon) and "
            "from N(m_{mu,n}, sigma_mu^2) w.p. varepsilon. "
            "UNIQUE SIGN CONVENTION: tau_{n,b} = m_{mu,n}(s_{n,b}) - m_{pi,n}(s_{n,b}) and target action residual "
            "R_{n,b} = a_{n,b} - m_{pi,n}(s_{n,b}) (so baseline residual is a_{n,b} - m_{mu,n}(s_{n,b}) = R_{n,b} - tau_{n,b}). "
            "Exact importance ratio MUST retain variance prefactor sigma_mu / sigma_pi: "
            "rho_{n,b} = pi_n(a_{n,b}|s_{n,b}) / ((1 - varepsilon)*pi_n(a_{n,b}|s_{n,b}) + varepsilon*mu_0(a_{n,b}|s_{n,b})) "
            "= L_{n,b} / ((1 - varepsilon)*L_{n,b} + varepsilon) with L_{n,b} = (sigma_mu / sigma_pi) * "
            "exp(-R_{n,b}^2 / (2 * sigma_pi^2) + (R_{n,b} - tau_{n,b})^2 / (2 * sigma_mu^2)) and TIGHT UPPER BOUND "
            "0 < rho_{n,b} <= 1 / (1 - varepsilon) = 4/3 (NEVER write 1/varepsilon or 4!). "
            "Dynamic kernel update: at each outer step n, P_{mu_n} = (1 - varepsilon)*P_{pi_n} + varepsilon*P_{mu_0} and its "
            "stationary distribution q_{mu_n} update dynamically with pi_n."
        ),
        "T": (
            "Behavior T tracks the PRE-update actor once per outer step. With the initial intercept separated, "
            "m_{mu,n}(s) = (1-eta_mu)^n b_mu + (theta_n^mu)^T psi(s) / sqrt(M), theta_0^mu = 0, "
            "theta_{n+1}^mu = theta_n^mu + eta_mu * (theta_n^pi - theta_n^mu), unique gap tau_{n,b} = m_{mu,n}(s_{n,b}) - m_{pi,n}(s_{n,b}), "
            "R_{n,b} = a_{n,b} - m_{pi,n}(s_{n,b}) = tau_{n,b} + sigma_mu * xi_{n,b}, Gaussian ratio rho_{n,b}, and dynamic per-step P_{mu_n}, q_{mu_n}."
        ),
        "D": (
            "Behavior D uses the PRE-update actor and behavior throughout batch n, with lambda=0.05 and eta_mu=0.10. "
            "Separate deterministic offsets from the zero-initialized residual vectors theta_0^pi = theta_0^mu = 0. "
            "M2 adds +eta_pi * lambda * (theta_n^mu - theta_n^pi) once OUTSIDE the batch sum. "
            "M3 is theta_{n+1}^mu = theta_n^mu + eta_mu * (theta_n^pi - theta_n^mu). "
            "Both offsets obey the same synchronous coupling, with no score increment. "
            "Use tau_{n,b} = m_{mu,n}(s_{n,b}) - m_{pi,n}(s_{n,b}), R_{n,b} = tau_{n,b} + sigma_mu * xi_{n,b}, "
            "rho_{n,b} = (sigma_mu / sigma_pi) * exp(-R_{n,b}^2/(2*sigma_pi^2) + (R_{n,b}-tau_{n,b})^2/(2*sigma_mu^2)), "
            "and dynamic per-step P_{mu_n}, q_{mu_n} from the current Gaussian behavior field."
        ),
    }[spec.behavior]
    samp_desc = {
        "I": f"Sampling I (i.i.d. stationary behavior sampling): s_{{n,b}} ~ {dyn_q_tag} independently for b = 1..B, s'_{{n,b}} ~ P(. | s_{{n,b}}, a_{{n,b}}).",
        "M": f"Sampling M (Continuing single-chain Markov trajectory): s_{{n,b+1}} = s'_{{n,b}} ~ P(. | s_{{n,b}}, a_{{n,b}}) under induced kernel P_{{\\mu_n}} with outer handoff s_{{n+1,1}} = s_{{n,B+1}}.",
        "T": (
            "Sampling T (Episodic/rollout batch): at the start of EACH outer step n, reset initial state s_{n,1} ~ p_0 "
            "(where p_0(s) = 1/S uniform over S=128 states, corresponding to train.py episodic rollout batch budget B), "
            "then propagate s_{n,b+1} = s'_{n,b} ~ P(. | s_{n,b}, a_{n,b}) for b = 1..B-1."
        ),
    }[spec.sampling]
    samp_desc += (
        " Each sampled action and successor have joint factor mu_n(a|s) P(s'|s,a). "
        "Use P_{mu_n}(s'|s) only after integrating out the action."
    )

    def _w_desc(role_name: str, w_code: str) -> str:
        mapping = {
            "unit": "constant unit weight `1` (MUST simplify directly to `1` / omit `k_c` or `k_a` symbol in the update equation!)",
            "fixed": "frozen state weight `k_0(s_{n,b}) = 1 + 0.5 x_{s_{n,b}}`",
            "exact": f"current-policy analytical discounted occupancy ratio `f_n^*(s_{{n,b}}) = d_{{\\pi_n,\\gamma}}(s_{{n,b}}) / {dyn_q_tag}(s_{{n,b}})`",
            "trace": f"emphatic followon scalar trace `F_{{n,b}}` governed by `F_{{n,b+1}} = {dyn_i_tag}(s'_{{n,b}}) + \\gamma\\rho_{{n,b}} F_{{n,b}}`",
            "learned": (
                "learned linear state-weight field `f_{\\eta,n}(s_{n,b}) = 1 + \\eta_n^\\top \\psi(s_{n,b}) / \\sqrt{M}` "
                "(MUST explicitly include the `1 +` baseline offset and `1/\\sqrt{M}` scaling!) governed by "
                f"`\\eta_{{n+1}} = \\eta_n + (\\eta_f / (B\\sqrt{{M}})) \\sum_{{b=1}}^B ({dyn_i_tag}(s'_{{n,b}}) + \\gamma\\rho_{{n,b}} f_{{\\eta,n}}(s_{{n,b}}) - f_{{\\eta,n}}(s'_{{n,b}})) \\psi(s'_{{n,b}})`"
            ),
        }
        return f"{role_name} (`{w_code}`): {mapping[w_code]}"

    eq_order = [
        "M1: Critic parameter vector batch update (w_{n+1}, with 1/\\sqrt{N} scaling)",
        "M2: Target actor parameter vector batch update (\\theta_{n+1}^\\pi, MUST include 1/\\sigma_\\pi^2 and 1/\\sqrt{M} scaling)",
        "M3: Behavior policy parameter vector update (\\theta_{n+1}^\\mu)",
    ]
    if spec.behavior == "D":
        eq_order[1] += r", also state b_{\pi,n+1} = b_{\pi,n} + \eta_\pi\lambda (b_{\mu,n} - b_{\pi,n}), b_{\pi,0}=0"
        eq_order[2] += r", also state b_{\mu,n+1} = b_{\mu,n} + \eta_\mu (b_{\pi,n} - b_{\mu,n}), b_{\mu,0}=b_\mu"
    idx = 4
    if spec.has_emphatic_trace:
        eq_order.append(f"M{idx}: Emphatic followon trace scalar recursion (F_{{n,b+1}})")
        idx += 1
    if spec.has_aux_y:
        eq_order.append(f"M{idx}: Fast-timescale GTD2/TDC auxiliary vector update (y_{{n+1}}, with 1/\\sqrt{{N}} scaling)")
        idx += 1
    if spec.has_learned_eta:
        eq_order.append(
            f"M{idx}: Learned emphatic state-multiplier update (\\eta_{{n+1}}) with explicit f_{{\\eta,n}}(s) = 1 + \\eta_n^\\top\\psi(s)/\\sqrt{{M}}"
        )
        idx += 1
    eq_order.append(
        f"M{idx}: One-step high-dimensional TD residual projection (\\Delta_{{n,b}} with explicit w_n^\\top\\phi(s)/\\sqrt{{N}})"
    )
    idx += 1
    eq_order.append(
        f"M{idx}: Policy fields {policy_fields_latex(spec)}, unique gap \\tau_{{n,b}} = m_{{\\mu,n}}(s_{{n,b}}) - m_{{\\pi,n}}(s_{{n,b}}), and target action residual R_{{n,b}} = a_{{n,b}} - m_{{\\pi,n}}(s_{{n,b}})"
    )
    idx += 1
    eq_order.append(f"M{idx}: Off-policy action importance sampling ratio (\\rho_{{n,b}})")
    idx += 1
    if spec.has_emphatic_trace:
        eq_order.append(f"M{idx}: Objective-induced state interest {dyn_i_tag}(s) & trajectory transition law")

    return {
        "objective_rule": obj_desc,
        "solver_rule": solver_desc,
        "behavior_rule": beh_desc,
        "sampling_rule": samp_desc,
        "critic_multiplier_rule": _w_desc("k_c", spec.kc),
        "actor_multiplier_rule": _w_desc("k_a", spec.ka),
        "dimensional_and_sign_locks": (
            "MANDATORY LOCKS: (1) M2 MUST contain 1/\\sigma_\\pi^2; (2) M1 & TD residual MUST carry 1/\\sqrt{N} on \\phi, "
            "while M2 & policy means m_\\pi, m_\\mu MUST carry 1/\\sqrt{M} on \\psi; (3) m_{\\mu,n}(s) MUST explicitly include "
            + ("b_{\\mu,n} with b_{\\mu,0}=b_\\mu" if spec.behavior == "D" else "baseline offset b_\\mu")
            + "; (4) \\tau_{n,b} = m_{\\mu,n}(s_{n,b}) - m_{\\pi,n}(s_{n,b}) sign MUST be unique and "
            "consistent with R_{n,b} = a_{n,b} - m_{\\pi,n}(s_{n,b}); (5) unit multiplier MUST simplify to 1; (6) learned "
            "f_{\\eta,n}(s) MUST include `1 +` offset."
            + (" (7) Behavior B MUST enforce 0 < \\rho_{n,b} <= 1/(1-\\varepsilon) = 4/3." if spec.behavior == "B" else "")
        ),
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
theorem dot_add_r (N : ℕ) (u v1 v2 : Vec) : dot N u (fun j => v1 j + v2 j) = dot N u v1 + dot N u v2
theorem dot_sub_l (N : ℕ) (u1 u2 v : Vec) : dot N (fun j => u1 j - u2 j) v = dot N u1 v - dot N u2 v
theorem dot_scale_l (N : ℕ) (c : ℝ) (u v : Vec) : dot N (fun j => c * u j) v = c * dot N u v
structure Param3 where (p_w : Vec) (p_pi : Vec) (p_mu : Vec)
structure Param4 where (p4_w : Vec) (p4_pi : Vec) (p4_mu : Vec) (p4_aux : Vec)
structure Param5 where (p5_w : Vec) (p5_pi : Vec) (p5_mu : Vec) (p5_y : Vec) (p5_eta : Vec)
structure ComplexVal where (re_part : ℝ) (im_part : ℝ)
structure NormExpectation (Omega : Type*) where
  E_val : (Omega → ℝ) → ℝ
  E_ext : ∀ f g, (∀ w, f w = g w) → E_val f = E_val g
  E_const : ∀ c, E_val (fun _ => c) = c
  E_lin : ∀ a b f g, E_val (fun w => a * f w + b * g w) = a * E_val f + b * E_val g
"""

COQ_FOUNDATIONS_COMMON_HEADER = """(* Read-Only Precompiled `V0001DMFT` / `V0032DMFT` API Signatures (Coq 8.20.1) *)
(* Standard imports (ALWAYS import all 5 V0001DMFT foundation modules so Vec, Mat, KernelBlocks, CollectiveOP, dot3, BiStdNormal, Param4, Param5, eq01..eq48 are in scope):
   From Coq Require Import Reals Lra Psatz.
   From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Open Scope R_scope. *)
(* Base types & finite-sum algebra:
   Definition Vec := nat -> R.
   Definition Mat := nat -> nat -> R.
   Fixpoint sumN (n : nat) (f : nat -> R) : R.
   Lemma sumN_ext : forall n f g, (forall i, (i < n)%nat -> f i = g i) -> sumN n f = sumN n g.
   Lemma sumN_zero : forall n, sumN n (fun _ => 0) = 0.
   Lemma sumN_plus : forall n f g, sumN n (fun i => f i + g i) = sumN n f + sumN n g.
   Lemma sumN_minus : forall n f g, sumN n (fun i => f i - g i) = sumN n f - sumN n g.
   Lemma sumN_scale_l : forall n c f, sumN n (fun i => c * f i) = c * sumN n f.
   Lemma sumN_scale_r : forall n c f, sumN n (fun i => f i * c) = sumN n f * c.
   Lemma sumN_comm : forall n1 n2 h, sumN n1 (fun i => sumN n2 (fun j => h i j)) = sumN n2 (fun j => sumN n1 (fun i => h i j)).
   Definition dot (N : nat) (u v : Vec) : R := sumN N (fun j => u j * v j).
   Record Param3 := mkParam3 { p_w : Vec; p_pi : Vec; p_mu : Vec }.
   Record Param4 := mkParam4 { p4_w : Vec; p4_pi : Vec; p4_mu : Vec; p4_aux : Vec }.
   Record Param5 := mkParam5 { p5_w : Vec; p5_pi : Vec; p5_mu : Vec; p5_y : Vec; p5_eta : Vec }.
   Record ComplexVal := mkC { re_part : R; im_part : R }.
   Record NormExpectation (Omega : Type) := mkNormExp {
     E_val : (Omega -> R) -> R;
     E_ext : forall f g, (forall w, f w = g w) -> E_val f = E_val g;
     E_const : forall c, E_val (fun _ => c) = c;
     E_lin : forall a b f g, E_val (fun w => a * f w + b * g w) = a * E_val f + b * E_val g
   }. (* NOTE: In Coq, record projections take Omega EXPLICITLY: write `E_val Omega E f`, `BSN_E Omega B2`, `BSN_Z1 Omega B2`, `BSN_Z2 Omega B2`! *) *)
"""


def _fgf_sector_headers(spec: RLConfigSpec) -> Tuple[str, str, str]:
    n_sec = len(spec.active_sectors)
    if n_sec == 3:
        lean_h = """def zero_sources : ℕ → Param3
def FGF_Z {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param3) (J : ℕ → Param3) : ComplexVal
theorem eq05_fgf_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param3) : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩
"""
        coq_h = """(* 3-Sector FGF in V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Definition zero_sources : nat -> Param3.
   Definition FGF_Z {Omega : Type} (E : NormExpectation Omega) (L N M : nat) (X_traj : Omega -> nat -> Param3) (J : nat -> Param3) : ComplexVal.
   Theorem eq05_fgf_zero_source_normalization : forall {Omega : Type} (E : NormExpectation Omega) L N M X_traj, FGF_Z E L N M X_traj zero_sources = mkC 1 0. *)
"""
        tag = "3-sector `Param3` (`FGF_Z ... zero_sources = ⟨1, 0⟩` / `mkC 1 0`)"
    elif n_sec == 4:
        lean_h = """-- MANDATORY 4-SECTOR TYPE (`Param4` — do NOT degrade to `Param3`!):
def zero_sources4 : ℕ → Param4
def FGF_Z4 {Omega : Type*} (E : NormExpectation Omega) (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4) (J : ℕ → Param4) : ComplexVal
theorem eq40_fgf4_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega) (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4) : FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩
"""
        coq_h = """(* MANDATORY 4-SECTOR TYPE (`Param4` in Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch — do NOT degrade to `Param3`!):
   Definition zero_sources4 : nat -> Param4.
   Definition FGF_Z4 {Omega : Type} (E : NormExpectation Omega) (L N M D4 : nat) (X_traj : Omega -> nat -> Param4) (J : nat -> Param4) : ComplexVal.
   Theorem eq40_fgf4_zero_source_normalization : forall {Omega : Type} (E : NormExpectation Omega) L N M D4 X_traj, FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0. *)
"""
        tag = "4-sector `Param4` (`FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩` / `mkC 1 0`; NEVER degrade to `Param3`!)"
    else:
        lean_h = """-- MANDATORY 5-SECTOR TYPE (`Param5` — do NOT degrade to `Param3` or `Param4`!):
def zero_sources5 : ℕ → Param5
def FGF_Z5 {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param5) (J : ℕ → Param5) : ComplexVal
theorem eq40b_fgf5_zero_source_normalization {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ) (X_traj : Omega → ℕ → Param5) : FGF_Z5 E L N M X_traj zero_sources5 = ⟨1, 0⟩
"""
        coq_h = """(* MANDATORY 5-SECTOR TYPE (`Param5` in Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch — do NOT degrade to `Param3`!):
   Definition zero_sources5 : nat -> Param5.
   Definition FGF_Z5 {Omega : Type} (E : NormExpectation Omega) (L N M : nat) (X_traj : Omega -> nat -> Param5) (J : nat -> Param5) : ComplexVal.
   Theorem eq40b_fgf5_zero_source_normalization : forall {Omega : Type} (E : NormExpectation Omega) L N M X_traj, FGF_Z5 E L N M X_traj zero_sources5 = mkC 1 0. *)
"""
        tag = "5-sector `Param5` (`FGF_Z5 E L N M X_traj zero_sources5 = ⟨1, 0⟩` / `mkC 1 0`; NEVER degrade to `Param3`!)"
    return lean_h, coq_h, tag


def _hst_phase_sector_headers(spec: RLConfigSpec) -> Tuple[str, str, str]:
    n_sec = len(spec.active_sectors)
    if n_sec == 3:
        lean_h = """def dot3 (N M : ℕ) (X Y : Param3) : ℝ := dot N X.p_w Y.p_w + dot M X.p_pi Y.p_pi + dot M X.p_mu Y.p_mu
theorem eq19_post_hst_linear_response_phase_grouping (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3) :
  dot3 N M Xhat { p_w := fun j => Xnext.p_w j - Xn.p_w j, p_pi := fun j => Xnext.p_pi j - Xn.p_pi j, p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
  - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
  dot3 N M Xhat { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
                  p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
                  p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }
"""
        coq_h = """(* In V0001DMFT.Step07_08_Saddle_Causality_HST:
   Definition dot3 (N M : nat) (X Y : Param3) : R := dot N (p_w X) (p_w Y) + dot M (p_pi X) (p_pi Y) + dot M (p_mu X) (p_mu Y).
   Theorem eq19_post_hst_linear_response_phase_grouping (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3) :
     dot3 N M Xhat {| p_w := fun j => p_w Xnext j - p_w Xn j; p_pi := fun j => p_pi Xnext j - p_pi Xn j; p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
     - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
     dot3 N M Xhat {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
                      p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
                      p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |}. *)
"""
        tag = "3-sector `Param3` phase grouping (`eq19_post_hst_linear_response_phase_grouping`)"
    elif n_sec == 4:
        lean_h = """-- MANDATORY 4-SECTOR HST GROUPING (`Param4` / `dot4` — do NOT degrade to `Param3`!):
def dot4 (N M D4 : ℕ) (X Y : Param4) : ℝ := dot N X.p4_w Y.p4_w + dot M X.p4_pi Y.p4_pi + dot M X.p4_mu Y.p4_mu + dot D4 X.p4_aux Y.p4_aux
theorem eq42_post_hst_4sec_phase_grouping (N M D4 : ℕ) (Xn Xnext Xhat Drift xi_step : Param4) :
  dot4 N M D4 Xhat { p4_w := fun j => Xnext.p4_w j - Xn.p4_w j, p4_pi := fun j => Xnext.p4_pi j - Xn.p4_pi j,
                     p4_mu := fun j => Xnext.p4_mu j - Xn.p4_mu j, p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
  - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
  dot4 N M D4 Xhat { p4_w := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j),
                     p4_pi := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j),
                     p4_mu := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j),
                     p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) }
"""
        coq_h = """(* MANDATORY 4-SECTOR HST GROUPING (`Param4` / `dot4` in Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch — do NOT degrade to `Param3`!):
   Definition dot4 (N M D4 : nat) (X Y : Param4) : R.
   Theorem eq42_post_hst_4sec_phase_grouping : forall N M D4 (Xn Xnext Xhat Drift xi_step : Param4),
     dot4 N M D4 Xhat {| p4_w := fun j => p4_w Xnext j - p4_w Xn j; p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
                         p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j; p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
     - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
     dot4 N M D4 Xhat {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
                         p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
                         p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
                         p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |}. *)
"""
        tag = "4-sector `Param4` phase grouping (`eq42_post_hst_4sec_phase_grouping`; NEVER degrade to `Param3`!)"
    else:
        lean_h = """-- MANDATORY 5-SECTOR HST GROUPING (`Param5` / `dot5` — do NOT degrade to `Param3`!):
def dot5 (N M : ℕ) (X Y : Param5) : ℝ := dot N X.p5_w Y.p5_w + dot M X.p5_pi Y.p5_pi + dot M X.p5_mu Y.p5_mu + dot N X.p5_y Y.p5_y + dot M X.p5_eta Y.p5_eta
theorem eq42b_post_hst_5sec_phase_grouping (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param5) :
  dot5 N M Xhat { p5_w := fun j => Xnext.p5_w j - Xn.p5_w j, p5_pi := fun j => Xnext.p5_pi j - Xn.p5_pi j,
                  p5_mu := fun j => Xnext.p5_mu j - Xn.p5_mu j, p5_y := fun j => Xnext.p5_y j - Xn.p5_y j,
                  p5_eta := fun j => Xnext.p5_eta j - Xn.p5_eta j }
  - dot5 N M Xhat Drift - dot5 N M Xhat xi_step =
  dot5 N M Xhat { p5_w := fun j => Xnext.p5_w j - (Xn.p5_w j + Drift.p5_w j + xi_step.p5_w j),
                  p5_pi := fun j => Xnext.p5_pi j - (Xn.p5_pi j + Drift.p5_pi j + xi_step.p5_pi j),
                  p5_mu := fun j => Xnext.p5_mu j - (Xn.p5_mu j + Drift.p5_mu j + xi_step.p5_mu j),
                  p5_y := fun j => Xnext.p5_y j - (Xn.p5_y j + Drift.p5_y j + xi_step.p5_y j),
                  p5_eta := fun j => Xnext.p5_eta j - (Xn.p5_eta j + Drift.p5_eta j + xi_step.p5_eta j) }
"""
        coq_h = """(* MANDATORY 5-SECTOR HST GROUPING (`Param5` / `dot5` in Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch):
   Definition dot5 (N M : nat) (X Y : Param5) : R.
   Theorem eq42b_post_hst_5sec_phase_grouping (N M : nat) (Xn Xnext Xhat Drift xi_step : Param5) :
     dot5 N M Xhat {| p5_w := fun j => p5_w Xnext j - p5_w Xn j; p5_pi := fun j => p5_pi Xnext j - p5_pi Xn j;
                      p5_mu := fun j => p5_mu Xnext j - p5_mu Xn j; p5_y := fun j => p5_y Xnext j - p5_y Xn j;
                      p5_eta := fun j => p5_eta Xnext j - p5_eta Xn j |}
     - dot5 N M Xhat Drift - dot5 N M Xhat xi_step =
     dot5 N M Xhat {| p5_w := fun j => p5_w Xnext j - (p5_w Xn j + p5_w Drift j + p5_w xi_step j);
                      p5_pi := fun j => p5_pi Xnext j - (p5_pi Xn j + p5_pi Drift j + p5_pi xi_step j);
                      p5_mu := fun j => p5_mu Xnext j - (p5_mu Xn j + p5_mu Drift j + p5_mu xi_step j);
                      p5_y := fun j => p5_y Xnext j - (p5_y Xn j + p5_y Drift j + p5_y xi_step j);
                      p5_eta := fun j => p5_eta Xnext j - (p5_eta Xn j + p5_eta Drift j + p5_eta xi_step j) |}. *)
"""
        tag = "5-sector `Param5` phase grouping (`eq42b_post_hst_5sec_phase_grouping`; NEVER degrade to `Param3`!)"
    return lean_h, coq_h, tag


def _path_action_contract(spec: RLConfigSpec) -> StepContract:
    """The two routes differ in current coefficients, not the quadratic split."""
    ngq = spec.has_emphatic_trace
    cid = spec.config_id
    theorem = cid.lower() + ("_ngq_step06_weighted_macro_split" if ngq else "_step06_macro_action_three_part_split")
    check = "ngq_step06_weighted_three_part_split" if ngq else "step06_macro_three_part_cancellation"
    goal = (
        f"Prove {theorem}, the finite-sum version of the eq12 split. State the path-indexed "
        "identity componentwise for arbitrary sector/time entries. Use sumN P over the flattened "
        "path p=(n,b) and sumN P over p' for the three contractions Caa, Cba, Cbb. "
        "For arbitrary pair kernels A,M,D : Mat, Caa p=sumN P (A p), Cba p=sumN P (M p), "
        "Cbb p=sumN P (D p). Given H=h, U=u, B*Q=sumN P Cbb, prove in the main conclusion "
        "B*(LH*H/2+LU*U+LQ*Q/2)-B*(LH*h/2+LU*u+Q*d/2) "
        "+sumN P (fun p => -(H*Caa p/2+U*Cba p+LQ*Cbb p/2)) "
        "= sumN P (fun p => -(h*Caa p/2+u*Cba p+d*Cbb p/2)). "
        "Use sumN_plus/minus and sumN_scale_l. For Coq unfold Rdiv before ring. "
        "No assumption of independent path indices."
    )
    return StepContract(
        step_index=6,
        step_code="Step06",
        slot_key="SLOT_STEP_06",
        title=f"Step 6: Three-Part Macroscopic Action on the Full Path ({cid})",
        math_objective=(
            r"Split the Step04 Gaussian quadratic action into \mathcal{S}_{\mathrm{pair}} + "
            r"\mathcal{S}_{\mathrm{AC}} + \sum_p \mathcal{S}_{\mathrm{traj},p} using the "
            r"Step05 path blocks and conjugate multipliers \Lambda. Keep kinetic and source terms separate."
        ),
        structural_obligations=(
            r"Per role z=\phi,\psi, p=(n,b), p'=(m,b') run over the full path. Include each "
            r"state-indexed field constraint once if present. Work with the log of the characteristic "
            r"function, i times the phase when Step04 writes exp(i S). Use the actual Step04 "
            r"currents J_p(s)=\sum_i\alpha_{pi}(s) X_i+\sum_a\beta_{pa}(s)\hat X_a, including all "
            r"signs, successor terms, width and batch factors. Both indices i,a carry sector and time. "
            r"Keep the trace factors in the currents when present.",
            r"Use C_p^{uv}=\sum_{p',s,t} u_p(s) K_z(s,t) v_{p'}(t)^\top and path blocks "
            r"H=h=(X_i\cdot X_j), U=u=(\hat X_a\cdot X_i), B Q=\sum_p C_p^{\beta\beta}, "
            r"D=(\hat X_a\cdot\hat X_c). B is batch size. Distinguish the path blocks from "
            r"any physical field averages or one-step force moments in Step05.",
            r"Use entrywise Frobenius pairings summed over roles. Pair B times the three conjugates "
            r"with H/2,U,Q/2. AC contains -B times the contractions of \Lambda_H with h/2, "
            r"\Lambda_U with u and Q with D/2. The trajectory term uses the negative contractions "
            r"of H/2,U,\Lambda_Q/2 with C_p^{\alpha\alpha}, C_p^{\beta\alpha}, C_p^{\beta\beta}. "
            r"Show cancellation on the defining constraints. Use K_z symmetry only after summing p,p' "
            r"to combine the two mixed terms. Recover -1/2 times the full Step04 quadratic form.",
        ),
        required_wls_assertions=(check,),
        wls_assertion_specs={check: (
            "Use two path indices with a symbolic symmetric Gram including its off-diagonal. "
            "Build the constrained Spair, SAC, StrajSum from the path blocks and compare their sum "
            "to SGAsum built independently as -1/2 times the full current quadratic. "
            "Leave Lambda_Q independent of Q throughout. SAC pairs Q with D. "
            "Keep the two roles separate, including a successor current, the actor, and all active "
            "auxiliary contributions. Use symbolic coefficients and include any trace in its force. "
            "Check the equality with Simplify."
        )},
        required_lean_theorem=theorem,
        lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER,
        lean_proof_goal_spec=goal,
        required_coq_theorem=theorem,
        coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER,
        coq_proof_goal_spec=goal,
    )


_CAUSAL_RESPONSE = (
    r"Differentiate the Step06 split in both directions. Set the saddle average of each of the six "
    r"variations to zero. The dual equations are averaged, e.g. \Lambda_Q^*=\langle D\rangle, "
    r"without imposing \Lambda_Q=D on each trajectory. At zero observable source insert separate "
    r"shifts -i v\cdot\hat X and -i e\cdot\alpha for update and local field constraints. "
    r"Use normalized shifted path laws in reverse time order. For \xi=(v,e), Y=(\hat X,\alpha), "
    r"write -\partial_{\xi_j}\partial_{\xi_k} Z[0;\xi]|_0=\langle Y_jY_k\rangle=0. "
    r"Thus \Lambda_H^*=\Lambda_Q^*=0. For each role, rows a=(sector,n) label updates and "
    r"columns i=(sector,m) label pre-update fields. U^*_{ai}=\langle\hat X_a\cdot X_i\rangle "
    r"equals i times the trace of the v_a derivative of the mean X_i, zero for m\le n. "
    r"Show that \langle\beta_{pa}(s)\alpha_{p'i}(t)\rangle equals i times the e_{p'i}(t) derivative "
    r"of the mean force coefficient \beta_{pa}(s). Thus B\Lambda_{U,ai}^*=\langle\sum_p C_p^{\beta\alpha}(a,i)\rangle "
    r"vanishes for m>n by causality of the force at n under later field perturbations. "
    r"Show the entrywise pairing \sum_{ai}\Lambda^*_{U,ai}U^*_{ai}=0 and hence "
    r"\mathcal{S}_{\mathrm{pair}}^*=0. The other entries may also vanish. The derivation summary must "
    r"identify the pure-response zeros and support conditions as premises of the formal pairing theorem. "
    r"The forward Gram projection recovers the physical fields modulo the Gram nullspaces. "
    r"Distinguish ambient coefficient count from rank, including low-width cells."
)

_CAUSAL_PROOF = (
    " Also prove in the public theorem the full-path implication from causal support to zero pairing. "
    "For time maps tA,tI on row and column indices, use U a i=0 when tI i <= tA a and "
    "LU a i=0 when tA a < tI i. Show sumN A (fun a => sumN I (fun i => LU a i * U a i)) = 0 "
    "by sumN_ext, sumN_zero and splitting on time order. Do not assume all responses vanish."
)

_CAUSAL_WLS = (
    "Verify the entrywise Frobenius pairing with rows labeling updates and columns pre-update states. "
    "At two times use Umat={{0,u12},{0,0}} and LUmat={{v11,0},{v21,v22}}. "
    "Retain four independent symbols. Check the pairing itself against zero with "
    'AssertZero["step07_causal_response_support",Simplify[Tr[Dot[Transpose[LUmat],Umat]]]]; '
    "Subtracting the four-entry sum from this trace would vanish for arbitrary matrices and miss "
    "every support error. This assertion is also replayed on two unconstrained symbolic matrices."
)


def build_dmft_step_contracts(spec: RLConfigSpec) -> List[StepContract]:
    gaussian = spec.dmft_route == "GAUSSIAN_10_STEP"
    steps = _build_gaussian_10_step_contracts(spec) if gaussian else _build_ngq_11_step_contracts(spec)
    saddle = steps[6]
    check = "step07_causal_response_support"
    steps[6] = replace(
        saddle,
        structural_obligations=(_CAUSAL_RESPONSE,) + saddle.structural_obligations,
        required_wls_assertions=saddle.required_wls_assertions + (check,),
        wls_assertion_specs={**saddle.wls_assertion_specs, check: _CAUSAL_WLS},
        lean_proof_goal_spec=saddle.lean_proof_goal_spec + _CAUSAL_PROOF,
        coq_proof_goal_spec=saddle.coq_proof_goal_spec + _CAUSAL_PROOF,
    )
    if spec.behavior != "D":
        return steps
    if gaussian:
        td = steps[1]
        reward_goal = (
            "Include as a conjunct for arbitrary real sampleReward the actual sampled TD identity "
            "sampleReward + gamma * proj_V N phi w s_next - proj_V N phi w s = "
            "sampleReward + (sqrt(N))^(-1) * (gamma * dot N w (phi s_next) - dot N w (phi s)). "
            "Unfold proj_V and use ring. Include the exact actor factor k_a*rho*Delta*R/(sigma_pi^2). "
            "A feature-linear surrogate reward cannot discharge the sampled reward identity."
        )
        steps[1] = replace(td,
            wls_assertion_specs={**td.wls_assertion_specs,
                "step02_td_residual_decomp": (
                    "Use the actual scalar sampled reward sampleReward. Check "
                    "sampleReward+gamma*wn*phisp/Sqrt[Ndim]-wn*phis/Sqrt[Ndim] equals "
                    "sampleReward+wn*(gamma*phisp-phis)/Sqrt[Ndim].")},
            lean_proof_goal_spec=td.lean_proof_goal_spec + " " + reward_goal,
            coq_proof_goal_spec=f"Prove Theorem {td.required_coq_theorem} combining dirac_eval elimination, "
                                "multiplier force decomposition and the sampled TD identity. " + reward_goal)
        if spec.solver == "TD" and spec.objective == "J":
            force = "step02_stochastic_force_scaling"
            coupling = "step02_force_and_coupling_scaling"
            steps[1] = replace(
                steps[1], required_wls_assertions=td.required_wls_assertions + (force,),
                wls_assertion_specs={
                    **steps[1].wls_assertion_specs, force: td.wls_assertion_specs[coupling],
                    coupling: (
                        "Compare two 2x2 matrices with rows target and behavior, columns parameter "
                        "coordinate and bias. Use independent symbols oldPi,oldMu,oldBiasPi,oldBiasMu,"
                        "etapi,etamu,lambdaD,Bbatch,Mdim,sumFpi. Form the first matrix by averaging "
                        "the sample updates and the second with the synchronous tracking matrix. "
                        "sumFpi is the unscaled actor force sum. The bias has no stochastic force. "
                        "AssertZero on the difference of the matrices, keeping the four residuals separate."
                    ),
                })
    def bind(step, claim):
        contract = steps[step-1]
        steps[step-1] = replace(contract,
            lean_proof_goal_spec=contract.lean_proof_goal_spec + " " + claim,
            coq_proof_goal_spec=contract.coq_proof_goal_spec + " " + claim)

    bind(1, "The public theorem must contain the active FGF_Z normalization and one-step kernel "
            "mass conservation. State the normalized expectation premise explicitly. Distinguish "
            "the source factor from the path measure. Derive the tracking Gaussian ratio from "
            "rho_from_densities or the two Gaussian PDFs in the public equality. The compact "
            "and expanded exponential forms are both acceptable.")
    bind(3, "Set the foundation reward vector, constant gap and random behavior force to zero. "
            "In the public theorem include the sampled scalar sampleReward. Derive the additive "
            "terms from the actual constraints: -Delhat*sampleReward, -tauhat*(bMu-bPi), "
            "-etaPi*lambda*<piHat,mu-pi>, -etaMu*<muHat,pi-mu>. Prove the split by expansion "
            "for each projected component as well as the multi-iteration Fourier identity. Keep "
            "terminal sources separate. For a real exponential source set the phase source to zero. "
            "Include the trace contribution when active.")
    for step in (4, 5, 6):
        bind(step, "Specialize any feature-linear reward vector w_R to the zero vector. The sampled "
                   "reward is already in the action term independent of these auxiliary fields.")
    projection = (
        "Prove the Gram projection in the public theorem for every active sector. For a table Z, "
        "scale r=1/sqrt(width), offset b and charge vector c, substitute x_j = r * sumN S "
        "(fun u => Z u j * c u). Show b + r * sumN width (fun j => Z s j * x_j) = "
        "b + sumN S (fun u => gram_from_Phi width (r*r) Z s u * c u) by sumN_comm. "
        "Use Phi with zero offset for the critic and the shared Psi for both policies with "
        "their pre-update offsets bPi and bMu. "
        + ("Include the learned eta projection using Psi with offset one. " if spec.has_learned_eta else "")
        + "No inverse or rank assumption is needed. Include both finite differences of the "
        "Step06 action, separately varying the three coordinates and their conjugates. "
        "The vanishing collective term follows from vanishing pure response averages and "
        "the two complementary time supports. State the response assumptions explicitly. "
        + ("The eq16 collective and trajectory identities are the equal-time special case. "
           "Do not apply a zero-U substitution across all times." if gaussian else "")
    )
    bind(7, projection)
    steps[6] = replace(
        steps[6],
        structural_obligations=steps[6].structural_obligations + (
            "Distinguish the constraints on a single path from the saddle averages H*=<h>, "
            "U*=<u>, BQ*=<sum Cbb>, B Lambda_H*=<sum Caa>, B Lambda_U*=<sum Cba>, "
            "Lambda_Q*=<D>. Carry over the Step05 and Step06 width convention. "
            "Use the coefficients accumulated from the original zero-initialized updates.",
        ),
    )
    hst = steps[7]
    steps[7] = replace(hst, structural_obligations=hst.structural_obligations + (
        "The Gaussian HST concerns the auxiliary fields before reweighting by transitions. "
        "Keep the conditional state, sampled reward and shared action in the force. "
        "Do not assign an unconditional Gaussian law to a nonlinear reward. "
        "Propagate the old pi/mu pair synchronously. Zero stochastic behavior force means "
        "no direct behavior noise, while its tracked state still has cross covariance. "
        "Use a square-root factor for a singular positive semidefinite covariance.",
    ))
    bind(8, "Separate any nonsingular completion of squares from the possibly degenerate "
            "covariance factorization. Omit vacuous side conjuncts from the public theorem.")
    if gaussian:
        response = (
            "For arbitrary dimension and symmetric P=N*Cov(X), set C=Cov(X,G), W=Cov(G), "
            "T=I+A=L+J with J the response of E[G]. With D=N*C-P*J^T and "
            "Sigma=N*W-J*P*J^T+L*D+D^T*L^T, prove entrywise "
            "L*P*L^T+N*(L*C+C^T*L^T+W)=T*P*T^T+Sigma. "
            "Allow equivalent names and expanded expressions. Derive the residual from C,W,P,J "
            "without defining it by subtraction from the desired result."
        )
        response += (
            " Differentiate the sampled path law as well as the force. Separate the path "
            "score product rule from the regularity needed to exchange integration and "
            "differentiation. Differentiate the stationary equation and its mass condition "
            "where q_mu enters. Keep the old policy pair synchronous."
        )
        if spec.sampling == "I":
            response += (
                " Given X, let u=E[g|X] and Q=E[gg^T|X]. In both main theorems and WLS, "
                "derive the off-diagonal moment u_i*u_k from two independent draws, "
                "then Q_ik/B+(1-1/B)*u_i*u_k. Average over X before subtracting "
                "E[u_i]*E[u_k]. A free scalar pair does not establish conditional independence."
            )
        steps[9] = replace(steps[9], structural_obligations=steps[9].structural_obligations + (response,))
        bind(10, "Include the centered covariance of the actual OLD-pair update in the main theorem. "
                 "Use etaPi and etaMu or equivalent tracking coefficients. Write a=(1-etaPi*lambda)*x+etaPi*lambda*y, "
                 "b=etaMu*x+(1-etaMu)*y for centered pi and mu components. For centered g,h "
                 "prove the product identity (a+g)*(b+h)=a*b+a*h+g*b+g*h in expanded coordinates, "
                 "specializing h=0 for tracking. Apply the batch identity with initial value L X, "
                 "and both cross terms. Do not assume any decorrelation in the full update. "
                 "Include the following matrix identity in the public theorem. " + response)
    else:
        bind(9, "For the canonical widths 4/5 and 1 use only nonnegative normalized weights, "
                "arbitrary xi_q and |tau_q|<=Btau. Derive the bound for the actual density ratio "
                "(5/4)*exp(xi_q^2/2-(25/32)*(xi_q+tau_q)^2) under sumN Q wq. The upper bound "
                "is (5/4)*exp((25/18)*Btau^2). Never assume the conclusion, a slack sum, "
                "a pointwise ratio bound or a free majorant. Derive each inequality before summing.")
        bind(11, "Bind each critic norm explicitly to sqrt(c_w^T K_phi c_w) in the theorem. "
                 "Use the actual normalized weights at the propagated nodes in the covariance. "
                 "Distinguish the count Q from R.")
    return steps


# =============================================================================
# Route A: 10-Step High-Dimensional Gaussian DMFT Contracts
# =============================================================================

def _build_gaussian_10_step_contracts(spec: RLConfigSpec) -> List[StepContract]:
    cid = spec.config_id
    clow = cid.lower()
    kc_s = kc_latex(spec)
    ka_s = ka_latex(spec)
    sec_str = active_sector_latex_list(spec)
    mov_str = movable_charge_sector_latex_list(spec)
    n_sec = len(spec.active_sectors)
    n_mov = 2 + (1 if spec.has_tracked_beta else 0) + (1 if spec.has_aux_y else 0) + (1 if spec.has_learned_eta else 0)
    is_beh_B = spec.behavior == "B"
    has_exact = "exact" in (spec.kc, spec.ka)
    dyn_q_tag = "q_{\\mu_n}" if spec.behavior in ("B", "T", "D") else "q_\\mu"
    dyn_P_tag = "P_{\\mu_n}" if spec.behavior in ("B", "T", "D") else "P_\\mu"
    dyn_i_tag = "i_n" if spec.behavior in ("B", "T", "D") else "i"

    extra_sector_note = []
    if spec.has_learned_eta:
        extra_sector_note.append(
            "MUST include the active learned-multiplier parameter sector `\\eta_n \\in \\mathbb{R}^M` "
            "(with source `J_n^\\eta`, conjugate `\\hat{\\eta}_n`, coupling `c_\\eta = \\eta_f/(B\\sqrt{M})`, "
            "and field `f_{\\eta,n}(s) = 1 + \\eta_n^\\top\\psi(s)/\\sqrt{M}` retaining the `1 +` baseline offset)."
        )
    if spec.has_aux_y:
        extra_sector_note.append(
            "MUST include the G2/TC auxiliary critic sector `y_n \\in \\mathbb{R}^N` "
            "(with source `J_n^y`, conjugate `\\hat{y}_n`, and coupling `c_y = \\eta_y/(B\\sqrt{N})`)."
        )
    if has_exact:
        extra_sector_note.append(
            f"MUST preserve the dynamic current-policy analytical occupancy ratio `f_n^*(s_{{n,b}}) = d_{{\\pi_n,\\gamma}}(s_{{n,b}})/{dyn_q_tag}(s_{{n,b}})`."
        )
    if spec.behavior in ("B", "T", "D"):
        extra_sector_note.append(
            f"Behavior `{spec.behavior}` induces an outer-step policy-dependent state transition kernel `{dyn_P_tag}` "
            f"and stationary distribution `{dyn_q_tag}` updating at every outer step `n`."
        )
    if spec.sampling in ("M", "T"):
        extra_sector_note.append(
            f"Sampling mode is `{spec.sampling}` (Markov trajectory transitions `s_{{n,b+1}} = s'_{{n,b}} \\sim P(\\cdot\\mid s_{{n,b}}, a_{{n,b}})` under `{dyn_P_tag}`); "
            "MUST account for Markov marginal conservation and intra-batch B-step state-conditional forward-backward bridge coupling!"
        )
    if spec.behavior == "D":
        extra_sector_note.append(_D_COUPLING)
    extra_oblig = tuple(extra_sector_note)

    fgf_lean_h, fgf_coq_h, fgf_goal_tag = _fgf_sector_headers(spec)
    hst_lean_h, hst_coq_h, hst_goal_tag = _hst_phase_sector_headers(spec)

    wls_src_rule = "Jw -> 0, Jpi -> 0, Jmu -> 0" + (", Jy -> 0" if spec.has_aux_y else "") + (", Jeta -> 0" if spec.has_learned_eta else "")
    wls_src_phase = "Jw*wn + Jpi*thpin + Jmu*thmun" + (" + Jy*yn" if spec.has_aux_y else "") + (" + Jeta*etan" if spec.has_learned_eta else "")

    # ---- Step 1 Contract (Behavior B vs A/T/D) ----
    if is_beh_B:
        step01 = StepContract(
            step_index=1,
            step_code="Step01",
            slot_key="SLOT_STEP_01",
            title=f"Step 1: Multi-Sector MSRJD Path FGF Z[J], Dynamic Mixture Kernel & 4/3-Bounded Ratio ({cid})",
            math_objective=(
                f"Construct the path-space MSRJD Field Generating Functional Z[J] across all active parameter sectors ({sec_str}) "
                f"over n = 0..L, prove Z[0] = 1, specify the dynamic varepsilon-mixture behavior law "
                f"\\mu_n(a\\mid s) = (1-\\varepsilon)\\pi_n(a\\mid s) + \\varepsilon\\mu_0(a\\mid s) (\\varepsilon = 1/4) with induced "
                f"dynamic transition kernel P_{{\\mu_n}} = (1-\\varepsilon)P_{{\\pi_n}} + \\varepsilon P_{{\\mu_0}} and stationary q_{{\\mu_n}}, "
                f"and express the bounded importance ratio \\rho_{{n,b}} = L_{{n,b}}/((1-\\varepsilon)L_{{n,b}}+\\varepsilon) \\in (0, 1/(1-\\varepsilon)] = (0, 4/3]."
            ),
            structural_obligations=(
                f"Include sources J_n^a for every active parameter sector ({sec_str}) inside Z[J] and state Z[0] = 1.",
                "Write the exact varepsilon-mixture policy \\mu_n(a\\mid s) = (1-\\varepsilon)\\pi_n(a\\mid s) + \\varepsilon\\mu_0(a\\mid s) with unique gap \\tau_{n,b} = m_{\\mu,n}(s_{n,b}) - m_{\\pi,n}(s_{n,b}) and R_{n,b} = a_{n,b} - m_{\\pi,n}(s_{n,b}).",
                "Write the variance-ratio relative likelihood L_{n,b} = (\\sigma_\\mu/\\sigma_\\pi)\\exp(-R_{n,b}^2/(2\\sigma_\\pi^2) + (R_{n,b}-\\tau_{n,b})^2/(2\\sigma_\\mu^2)) and tight upper bound 0 < \\rho_{n,b} \\le \\frac{1}{1-\\varepsilon} = \\frac{4}{3} (NEVER write 1/\\varepsilon or 4!).",
                "State the dynamic per-step mixture Markov kernel P_{\\mu_n} = (1-\\varepsilon)P_{\\pi_n} + \\varepsilon P_{\\mu_0} and stationary q_{\\mu_n}.",
            ) + extra_oblig,
            required_wls_assertions=("step01_zero_source_norm", "step01_mixture_rho_rational_and_4_3_bound"),
            wls_assertion_specs={
                "step01_zero_source_norm": f"Define symbolic multi-sector phase `phaseJ = {wls_src_phase}`, `Zsrc = Exp[phaseJ] /. {{{wls_src_rule}}}`, and assert `Zsrc - 1 == 0`.",
                "step01_mixture_rho_rational_and_4_3_bound": (
                    "Declare `DeclarePositive[\"sigpi\", \"sigmu\", \"Lval\"]`; define `piPdf = (1/sigpi)*Exp[-Ract^2/(2*sigpi^2)]`, "
                    "`mu0Pdf = (1/sigmu)*Exp[-(Ract - tau)^2/(2*sigmu^2)]`, `Lratio = (sigmu/sigpi)*Exp[-Ract^2/(2*sigpi^2) + (Ract - tau)^2/(2*sigmu^2)]`, "
                    "verify `Simplify[piPdf/((1 - epsmix)*piPdf + epsmix*mu0Pdf) - Lratio/((1 - epsmix)*Lratio + epsmix)] == 0`, and verify canonical ceiling "
                    "`Simplify[(1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix)) - epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix))] == 0` (at `epsmix = 1/4`, `1/(1 - 1/4) == 4/3`)."
                ),
            },
            required_lean_theorem=f"{clow}_step01_fgf_and_rho_identity",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + fgf_lean_h + """def gauss_pdf (m sig x : ℝ) : ℝ
def mu_mix_pdf (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ
def rho_mix_from_densities (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ
def likelihood_pi_over_mu0 (sig_pi sig_mu0 R_pi R_mu0 : ℝ) : ℝ
def rho_mix_rational (eps L_ratio : ℝ) : ℝ
def P_mix_kernel (eps : ℝ) (P_pi P_mu0 : ℕ → ℕ → ℝ) (s sp : ℕ) : ℝ
theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound
  (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
  let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
  let pi_val  := gauss_pdf m_pi sig_pi a
  let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
  let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
  (rho_val = rho_mix_rational eps L_ratio) ∧ (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
  ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧ (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val)
theorem eq44_dynamic_mixture_markov_kernel_mass_conservation
  (S_cnt : ℕ) (eps : ℝ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
  (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
  (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
  (hp : sumN S_cnt p_cur = 1) :
  (∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
  sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step01_fgf_and_rho_identity` in `namespace {cid}Cert` combining: "
                f"(1) {fgf_goal_tag}, "
                "(2) Behavior-B rational mixture importance-ratio identity & tight bound `0 < rho <= 1/(1 - eps)` (`= 4/3` at `eps = 1/4`) via `eq43_behavior_B_mixture_importance_ratio_and_tight_bound` (NEVER use Behavior-A `eq02_v0001_gaussian_importance_ratio`!), and "
                "(3) Dynamic mixture Markov kernel mass conservation via `eq44_dynamic_mixture_markov_kernel_mass_conservation`."
            ),
            required_coq_theorem=f"{clow}_step01_fgf_and_rho_identity",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + fgf_coq_h + """(* In V0001DMFT.Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch:
   Definition mu_mix_pdf (eps m_pi m_mu0 sig_pi sig_mu0 a : R) : R.
   Definition rho_mix_from_densities (eps m_pi m_mu0 sig_pi sig_mu0 a : R) : R.
   Definition likelihood_pi_over_mu0 (sig_pi sig_mu0 R_pi R_mu0 : R) : R.
   Definition rho_mix_rational (eps L_ratio : R) : R.
   Definition P_mix_kernel (eps : R) (P_pi P_mu0 : nat -> nat -> R) (s sp : nat) : R.
   Theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound :
     forall eps m_pi m_mu0 sig_pi sig_mu0 a,
       0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
       let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
       let pi_val  := gauss_pdf m_pi sig_pi a in
       let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
       let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
       (rho_val = rho_mix_rational eps L_ratio) /\\ (0 < rho_val /\\ rho_val <= 1 / (1 - eps)) /\\
       (1 / (1 - (1 / 4)) = 4 / 3) /\\ (mu_val * rho_val = pi_val /\\ mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val).
   Theorem eq44_dynamic_mixture_markov_kernel_mass_conservation :
     forall S_cnt eps p_cur P_pi P_mu0,
       (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
       (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
       sumN S_cnt p_cur = 1 ->
       (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\\
       sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1. *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step01_fgf_and_rho_identity` establishing {fgf_goal_tag}, "
                "Behavior-B rational mixture importance-ratio & `<= 1/(1 - eps) = 4/3` bound (`eq43`), and dynamic mixture Markov kernel mass conservation (`eq44`)."
            ),
        )
    else:
        step01 = StepContract(
            step_index=1,
            step_code="Step01",
            slot_key="SLOT_STEP_01",
            title=f"Step 1: Multi-Sector MSRJD Path Generating Functional Z[J], Markov Law & Importance Ratio ({cid})",
            math_objective=(
                f"Construct the path-space MSRJD Field Generating Functional Z[J] across all active parameter sectors ({sec_str}) "
                f"over n = 0..L, state the sampling transition law (sampling={spec.sampling}) and zero-source normalization Z[0] = 1, "
                f"and expand the Gaussian action importance ratio rho_{{n,b}} in terms of tau_{{n,b}} and xi_{{n,b}}."
            ),
            structural_obligations=(
                f"Include sources J_n^a for every active parameter sector ({sec_str}) inside Z[J].",
                "Prove exact zero-source unit normalization Z[0] = 1.",
                "Write the exact action residual R_{n,b} = a_{n,b} - m_{\\pi,n}(s_{n,b}) = \\tau_{n,b} + \\sigma_\\mu \\xi_{n,b} (with \\tau_{n,b} = m_{\\mu,n}(s_{n,b}) - m_{\\pi,n}(s_{n,b})) and Gaussian log-importance ratio identity.",
            ) + extra_oblig,
            required_wls_assertions=("step01_zero_source_norm", "step01_rho_exponent_split"),
            wls_assertion_specs={
                "step01_zero_source_norm": f"Define symbolic multi-sector phase `phaseJ = {wls_src_phase}`, apply `/. {{{wls_src_rule}}}`, and assert `Z0 - 1 == 0`.",
                "step01_rho_exponent_split": "Set `Ract = tau + sigmu*xi`, compare compact Gaussian log-ratio `-Ract^2/(2*sigpi^2) + xi^2/2` against expanded quadratic form in `(tau, xi)`, and assert their difference simplifies to `0`.",
            },
            required_lean_theorem=f"{clow}_step01_fgf_and_rho_identity",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + fgf_lean_h + """def rho_from_densities (m_pi m_mu sig_pi sig_mu a : ℝ) : ℝ
def rho_compact_R (sig_pi sig_mu tau xi : ℝ) : ℝ
def rho_expanded_tau_xi (sig_pi sig_mu tau xi : ℝ) : ℝ
theorem eq02_v0001_gaussian_importance_ratio (m_pi m_mu sig_pi sig_mu xi : ℝ) (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu) :
  rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
  rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step01_fgf_and_rho_identity` in `namespace {cid}Cert` combining "
                f"{fgf_goal_tag}, Gaussian importance-ratio density-to-expanded identity "
                "(`rho_from_densities ... = rho_expanded_tau_xi ...`), AND Markov row-stochastic marginal mass conservation "
                "(`sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1` when `sumN S_cnt p_cur = 1` and `∀ s < S_cnt, sumN S_cnt (P_mu s) = 1`)."
            ),
            required_coq_theorem=f"{clow}_step01_fgf_and_rho_identity",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + fgf_coq_h + """(* In V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Theorem eq02_v0001_gaussian_importance_ratio : forall m_pi m_mu sig_pi sig_mu xi, 0 < sig_pi -> 0 < sig_mu ->
     rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi /\\
     rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi.
   In V0032DMFT.V0032_Step01_06_Micro_Fourier_MacroAction:
   Theorem v0032_eq00_markov_marginal_mass_conservation : forall S_cnt p_cur P_mu,
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur. *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step01_fgf_and_rho_identity` establishing {fgf_goal_tag}, "
                "Gaussian importance-ratio expansion (`rho_from_densities = rho_expanded_tau_xi`), and Markov marginal mass conservation."
            ),
        )

    # ---- Step 3 Fourier Split Header (3-sector vs 4-sector) ----
    if n_sec == 4:
        step03_lean_h = LEAN_FOUNDATIONS_COMMON_HEADER + """-- MANDATORY 4-SECTOR FOURIER SPLIT (`Param4` — do NOT degrade to `Param3`!):
structure AuxFieldsB where
  Del_b : ℕ → ℝ
  tau_b : ℕ → ℝ
  Delhat_b : ℕ → ℝ
  tauhat_b : ℕ → ℝ
  Fw_b : ℕ → ℝ
  Fpi_b : ℕ → ℝ
  Fmu_b : ℕ → ℝ
def S_fourier_4sec_step_LHS (N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ) (phi psi feat4 : ℕ → Vec) (w_R : Vec) (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB) (F4_b fl4_b fhat4_b : ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ) : ℝ
def S_kin_4sec_step (N M D4 B : ℕ) (b_mu b_aux4 : ℝ) (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB) (fl4_b fhat4_b : ℕ → ℝ) : ℝ
def S_feature_4sec_step (N M D4 B : ℕ) (gamma cw cpi cmu c4 : ℝ) (phi psi feat4 : ℕ → Vec) (w_R : Vec) (Xn Xhat : Param4) (aux : AuxFieldsB) (F4_b fhat4_b : ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ) : ℝ
theorem eq41_multi_iteration_fourier_4sec_split (L N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
  (phi psi feat4 : ℕ → ℕ → Vec) (w_R : Vec) (X_path Xhat_path J_path : ℕ → Param4) (aux_path : ℕ → AuxFieldsB)
  (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ → ℕ) :
  sumN L (fun n => S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) =
  sumN L (fun n => S_kin_4sec_step N M D4 B b_mu b_aux4 (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (fl4_path n) (fhat4_path n)) +
  sumN L (fun n => S_feature_4sec_step N M D4 B gamma cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n) (aux_path n) (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n))
"""
        step03_coq_h = COQ_FOUNDATIONS_COMMON_HEADER + """(* MANDATORY 4-SECTOR FOURIER SPLIT (`Param4` in Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch — do NOT degrade to `Param3`!):
   Record AuxFieldsB := mkAuxB { Del_b : nat -> R; tau_b : nat -> R; Delhat_b : nat -> R; tauhat_b : nat -> R; Fw_b : nat -> R; Fpi_b : nat -> R; Fmu_b : nat -> R }.
   Theorem eq41_multi_iteration_fourier_4sec_split :
     forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
            (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
            (X_path Xhat_path J_path : nat -> Param4) (aux_path : nat -> AuxFieldsB)
            (F4_path fl4_path fhat4_path : nat -> nat -> R) (s_of s_next_of s4_of : nat -> nat -> nat),
       sumN L (fun n => S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) =
       sumN L (fun n => S_kin_4sec_step N M D4 B b_mu b_aux4 (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (fl4_path n) (fhat4_path n)) +
       sumN L (fun n => S_feature_4sec_step N M D4 B gamma cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n) (aux_path n) (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)). *)
"""
        step03_goal = f"Prove `theorem {clow}_step03_multi_iteration_fourier_split` using 4-sector `Param4` (`eq41_multi_iteration_fourier_4sec_split`; NEVER degrade to 3-sector `Param3`!)."
    else:
        step03_lean_h = LEAN_FOUNDATIONS_COMMON_HEADER + """structure AuxFieldsB where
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
"""
        step03_coq_h = COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Record AuxFieldsB := mkAuxB { Del_b : nat -> R; tau_b : nat -> R; Delhat_b : nat -> R; tauhat_b : nat -> R; Fw_b : nat -> R; Fpi_b : nat -> R; Fmu_b : nat -> R }.
   Theorem eq07b_multi_iteration_fourier_split :
     forall (L N M B : nat) (gamma b_mu cw cpi cmu : R) (phi psi : nat -> nat -> Vec) (w_R : Vec)
            (X_path Xhat_path J_path : nat -> Param3) (aux_path : nat -> AuxFieldsB) (s_of s_next_of : nat -> nat -> nat),
       sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
       sumN L (fun n => S_kin_src_aux_step N M B b_mu (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)) +
       sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)). *)
"""
        step03_goal = f"Prove `theorem {clow}_step03_multi_iteration_fourier_split` certifying the multi-iteration Fourier split (`eq07b_multi_iteration_fourier_split`, extended via `Param5` if 5 sectors)."

    # ---- Step 9 Contract (Behavior B vs A/T/D) ----
    if is_beh_B:
        step09 = StepContract(
            step_index=9,
            step_code="Step09",
            slot_key="SLOT_STEP_09",
            title=f"Step 9: Mixture Action Change-of-Measure, Tight 4/3 Second-Moment Bound & Bivariate Wick Contractions ({cid})",
            math_objective=(
                "Integrate over the varepsilon-mixture behavior action law a ~ \\mu_n(\\cdot\\mid s) = (1-\\varepsilon)\\pi_n + \\varepsilon\\mu_0 "
                "(\\varepsilon = 1/4): prove exact p = 1 unbiasedness (\\E_{a\\sim\\mu_n}[\\rho_{n,b}\\mid\\tau] = 1, "
                "\\E_{a\\sim\\mu_n}[\\rho_{n,b} R_{n,b}\\mid\\tau] = 0), derive the globally bounded p = 2 mixture second-moment integral "
                "M_{\\rho^2}^{\\mathrm{mix}}(\\tau) = \\E_{a\\sim\\mu_n}[\\rho_{n,b}^2\\mid\\tau] = \\int \\frac{\\pi_n(a\\mid s)^2}{(1-\\varepsilon)\\pi_n(a\\mid s)+\\varepsilon\\mu_0(a\\mid s)}\\,\\dd a "
                "\\in [1, \\frac{1}{1-\\varepsilon}] = [1, \\frac{4}{3}] eliminating any Gaussian variance pole (v_{\\mathrm{crit}} = +\\infty, "
                "ZERO \\exp(\\tau^2/h) and ZERO h - 2C_{\\tau\\tau} pole!), and combine with bivariate Gaussian (\\Delta,\\tau) \\sim \\mathcal{N}(\\mu_n, C_n) Wick moments."
            ),
            structural_obligations=(
                "State exact p = 1 mixture change-of-measure identities `\\E_{a\\sim\\mu_n}[\\rho_{n,b}\\mid\\tau] = 1` and `\\E_{a\\sim\\mu_n}[\\rho_{n,b} R_{n,b}\\mid\\tau] = 0`.",
                "Write the bounded p = 2 mixture second-moment integral `\\E_{a\\sim\\mu_n}[\\rho_{n,b}^2\\mid\\tau] \\le \\frac{1}{1-\\varepsilon} = \\frac{4}{3}` (and score-weighted `\\E_{a\\sim\\mu_n}[\\rho_{n,b}^2 R_{n,b}^2\\mid\\tau] \\le \\frac{\\sigma_\\pi^2}{1-\\varepsilon}`), explicitly confirming pole-free global validity (`v_{\\mathrm{crit}} = +\\infty`).",
                "STRICTLY FORBIDDEN on Behavior B: NEVER write Behavior-A unbounded `\\exp(\\tau^2/h)`, NEVER write `v_s < h/2 = 0.68` or `h - 2C_{\\tau\\tau}`, and NEVER write `\\rho \\le 1/\\varepsilon` or `4`!",
                "Include the bivariate Gaussian conditional/Wick moment contraction for `(\\Delta, \\tau) \\sim \\mathcal{N}(\\mu_n, C_n)`.",
            ),
            required_wls_assertions=(
                "step09_p1_mixture_radon_nikodym",
                "step09_p2_mixture_tight_4_3_ceiling",
                "step09_wick_2d_deg4",
            ),
            wls_assertion_specs={
                "step09_p1_mixture_radon_nikodym": (
                    "Declare `DeclarePositive[\"piVal\", \"mu0Val\", \"sigpi\"]`; set `muMix = (1 - epsmix)*piVal + epsmix*mu0Val`, "
                    "`rhoMix = piVal / muMix`, verify `Simplify[muMix * rhoMix - piVal] == 0`, AND verify `GaussianExpectation1D[Ract, Ract, 0, sigpi^2] == 0`."
                ),
                "step09_p2_mixture_tight_4_3_ceiling": (
                    "Verify `(1/(1 - epsmix))*piVal - muMix*(rhoMix^2)` simplifies to `(epsmix/(1 - epsmix))*piVal*mu0Val/muMix` "
                    "(proving `muMix*rhoMix^2 <= (1/(1 - epsmix))*piVal`), and at `epsmix -> 1/4` verify `(1/(1 - epsmix) /. {epsmix -> 1/4}) - 4/3 == 0`."
                ),
                "step09_wick_2d_deg4": (
                    "Evaluate `WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt]` and assert equality with "
                    "`(mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2`."
                ),
            },
            required_lean_theorem=f"{clow}_step09_tilted_gaussian_and_wick_moments",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure BiStdNormal (Omega : Type*) where
  BSN_E : NormExpectation Omega
  BSN_Z1 : Omega → ℝ
  BSN_Z2 : Omega → ℝ
theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound
  (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
  let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
  let pi_val  := gauss_pdf m_pi sig_pi a
  let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
  let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
  (rho_val = rho_mix_rational eps L_ratio) ∧ (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
  ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧ (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val)
theorem eq25_wick_2d_gaussian_moments_1_to_4 {Omega : Type*} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : ℝ) :
  let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
  let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
  let vD := a_d ^ 2 + b_d ^ 2; let vT := s_t ^ 2; let cDT := a_d * s_t
  (B2.BSN_E.E_val D_rv = mD) ∧ (B2.BSN_E.E_val T_rv = mtau) ∧
  (B2.BSN_E.E_val (fun w => D_rv w ^ 2) = mD ^ 2 + vD) ∧
  (B2.BSN_E.E_val (fun w => D_rv w * T_rv w) = mD * mtau + cDT) ∧
  (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w) = (mD ^ 2 + vD) * mtau + 2 * mD * cDT) ∧
  (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) = (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2)
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step09_tilted_gaussian_and_wick_moments` in `namespace {cid}Cert` combining "
                "Behavior-B `p=1` Radon-Nikodym change-of-measure & `p=2` tight `1/(1 - eps) = 4/3` second-moment bound (`eq43_behavior_B_mixture_importance_ratio_and_tight_bound`; "
                "NEVER invoke Behavior-A `eq22_action_exponent_p2_completion_of_squares`!) AND 4th-order 2D Gaussian Wick contractions (`eq25_wick_2d_gaussian_moments_1_to_4`)."
            ),
            required_coq_theorem=f"{clow}_step09_tilted_gaussian_and_wick_moments",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Record BiStdNormal (Omega : Type) := mkBiSN { BSN_E : NormExpectation Omega; BSN_Z1 : Omega -> R; BSN_Z2 : Omega -> R }.
   (* IMPORTANT: Write `BSN_E Omega B2`, `BSN_Z1 Omega B2`, `BSN_Z2 Omega B2`, and `E_val Omega E ...` with explicit `Omega`! *)
   Theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound (eps m_pi m_mu0 sig_pi sig_mu0 a : R) :
     0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
     let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val  := gauss_pdf m_pi sig_pi a in
     let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\\ (0 < rho_val /\\ rho_val <= 1 / (1 - eps)) /\\
     (1 / (1 - (1 / 4)) = 4 / 3) /\\ (mu_val * rho_val = pi_val /\\ mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val).
   Theorem eq25_wick_2d_gaussian_moments_1_to_4 {Omega : Type} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : R) :
     let E := BSN_E Omega B2 in let Z1 := BSN_Z1 Omega B2 in let Z2 := BSN_Z2 Omega B2 in
     let tau := fun w => mtau + s_t * Z1 w in let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t^2 in let c_Dt := a_d * s_t in let v_D := a_d^2 + b_d^2 in
     E_val Omega E Delta = mD /\\ E_val Omega E tau = mtau /\\
     E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt /\\
     E_val Omega E (fun w => (Delta w)^2) = mD^2 + v_D /\\
     E_val Omega E (fun w => (Delta w)^2 * tau w) = (mD^2 + v_D) * mtau + 2 * mD * c_Dt /\\
     E_val Omega E (fun w => (Delta w)^2 * (tau w)^2) = (mD^2 + v_D) * (mtau^2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt^2. *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step09_tilted_gaussian_and_wick_moments` combining `eq43_behavior_B_mixture_importance_ratio_and_tight_bound` "
                "(proving `mu * rho = pi`, `mu * rho^2 <= (1/(1 - eps)) * pi`, and `1/(1 - 1/4) = 4/3`; NEVER use Behavior-A `eq22`) and `eq25_wick_2d_gaussian_moments_1_to_4`."
            ),
        )
    else:
        step09 = StepContract(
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
                "State `h = 2\\sigma_\\mu^2 - \\sigma_\\pi^2 > 0`, `v_{\\mathrm{crit}} = h/2`, `\\E_\\xi[\\rho\\mid\\tau]=1`, and `\\E_\\xi[\\rho^2\\mid\\tau] = \\frac{\\sigma_\\mu^2}{\\sigma_\\pi\\sqrt{h}}\\exp(\\tau^2/h)`.",
                "Write the tilted covariance denominators `h - 2C_{\\tau\\tau}` and degree-4 bivariate Wick identity `\\E_{\\tilde{\\mathcal{N}}}[\\Delta^2\\tau^2]`.",
                r"Use v_s = Var(m_\pi(s) - m_\mu(s)) = C_{\pi\pi} + C_{\mu\mu} - 2C_{\pi\mu} "
                r"within each Gaussian component. Convert any sqrt(N)-scaled covariance back to field variance first.",
            ),
            required_wls_assertions=("step09_p1_importance_mean", "step09_p2_importance_second_moment", "step09_wick_2d_deg4"),
            wls_assertion_specs={
                "step09_p1_importance_mean": "Verify `p=1` exponent completion of squares `-xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2) == -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2`.",
                "step09_p2_importance_second_moment": "Verify `p=2` exponent completion of squares with `h = 2*sigmu^2 - sigpi^2`: `-xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2)` equals `-(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h` (substitute the symbol `/. {h -> 2*sigmu^2 - sigpi^2}` before Simplify).",
                "step09_wick_2d_deg4": "Evaluate `WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt]` and assert equality with `(mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2`.",
            },
            required_lean_theorem=f"{clow}_step09_tilted_gaussian_and_wick_moments",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure BiStdNormal (Omega : Type*) where
  BSN_E : NormExpectation Omega
  BSN_Z1 : Omega → ℝ
  BSN_Z2 : Omega → ℝ
theorem eq22_action_exponent_p2_completion_of_squares (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0) (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
  let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
  (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
  (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧ (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25)
theorem eq25_wick_2d_gaussian_moments_1_to_4 {Omega : Type*} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : ℝ) :
  let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
  let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
  let vD := a_d ^ 2 + b_d ^ 2; let vT := s_t ^ 2; let cDT := a_d * s_t
  (B2.BSN_E.E_val D_rv = mD) ∧ (B2.BSN_E.E_val T_rv = mtau) ∧
  (B2.BSN_E.E_val (fun w => D_rv w ^ 2) = mD ^ 2 + vD) ∧
  (B2.BSN_E.E_val (fun w => D_rv w * T_rv w) = mD * mtau + cDT) ∧
  (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w) = (mD ^ 2 + vD) * mtau + 2 * mD * cDT) ∧
  (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) = (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2)
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_step09_tilted_gaussian_and_wick_moments` in `namespace {cid}Cert` proving `p=2` importance exponent completion of squares and 4th-order 2D Gaussian Wick contraction.",
            required_coq_theorem=f"{clow}_step09_tilted_gaussian_and_wick_moments",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
   Record BiStdNormal (Omega : Type) := mkBiSN { BSN_E : NormExpectation Omega; BSN_Z1 : Omega -> R; BSN_Z2 : Omega -> R }.
   (* IMPORTANT: Write `BSN_E Omega B2`, `BSN_Z1 Omega B2`, `BSN_Z2 Omega B2`, and `E_val Omega E ...` with explicit `Omega`, and note exact conjunct order `(Delta * tau)` before `(Delta^2)` in `eq25`! *)
   Theorem eq22_action_exponent_p2_completion_of_squares (sig_pi sig_mu tau xi : R) :
     sig_pi <> 0 -> let h := 2 * sig_mu^2 - sig_pi^2 in h <> 0 ->
     (- (xi^2) / 2 + 2 * (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2) =
      - (h / (2 * sig_pi^2)) * (xi + (2 * sig_mu / h) * tau)^2 + (tau^2) / h) /\\
     (2 * 1^2 - (4 / 5)^2 = 34 / 25 /\\ (2 * 1^2 - (4 / 5)^2) / 2 = 17 / 25).
   Theorem eq25_wick_2d_gaussian_moments_1_to_4 {Omega : Type} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : R) :
     let E := BSN_E Omega B2 in let Z1 := BSN_Z1 Omega B2 in let Z2 := BSN_Z2 Omega B2 in
     let tau := fun w => mtau + s_t * Z1 w in let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t^2 in let c_Dt := a_d * s_t in let v_D := a_d^2 + b_d^2 in
     E_val Omega E Delta = mD /\\ E_val Omega E tau = mtau /\\
     E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt /\\
     E_val Omega E (fun w => (Delta w)^2) = mD^2 + v_D /\\
     E_val Omega E (fun w => (Delta w)^2 * tau w) = (mD^2 + v_D) * mtau + 2 * mD * c_Dt /\\
     E_val Omega E (fun w => (Delta w)^2 * (tau w)^2) = (mD^2 + v_D) * (mtau^2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt^2. *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step09_tilted_gaussian_and_wick_moments` combining `eq22_action_exponent_p2_completion_of_squares` and `eq25_wick_2d_gaussian_moments_1_to_4`.",
        )

    # ---- Step 10 Additional Final-Step Obligations ----
    step10_extra: List[str] = [
        r"Use X_{n+1}=L X_n+G_n where L is the synchronous deterministic map (identity on uncoupled blocks), "
        r"G_n=B^{-1}\sum_b g_b includes step sizes once and excludes the deterministic coupling. "
        r"With V=Cov(X), C_{XG}=Cov(X,G), C_{GG}=Cov(G), derive "
        r"V'=LVL^\top+LC_{XG}+C_{XG}^\top L^\top+C_{GG}, P'=NV'. "
        r"Center G by E[G] alone. If A_n denotes the Jacobian of the full increment, "
        r"I+A_n=L+\partial E[G]/\partial\bar X. Include the identity exactly once. "
        r"For the equivalent response form define the residual from these same moments, retaining cross terms.",
        (r"For conditionally iid samples let b(X)=E[g|X], Q_1=E[gg^\top]. "
         r"E[G]=E[b], C_{GG}=(Q_1-E[b]E[b]^\top)/B+(1-1/B)Cov(b(X)). "
         r"The linear-response simplification of Cov(b) is a special case."
         if spec.sampling == "I" else
         r"Compute the ordered-path batch covariance C_{GG}=B^{-2}\sum_{b,c}Cov(g_b,g_c) including both off-diagonal orders. "
         r"Keep the conditional state/phase masses and parameter cross moments. The iid reduction is a separate algebraic identity."),
    ]
    if spec.sampling == "T":
        step10_extra.append(
            "SAMPLING `T` RESET OBLIGATION: Explicitly write the outer-step episodic start-distribution reset "
            "`p_{n,1} = p_0 = \\frac{1}{S}\\mathbf{1}` at `b = 1` of EVERY outer iteration `n`, followed by "
            f"`p_{{n,b+1}}^\\top = p_{{n,b}}^\\top {dyn_P_tag}` for `b = 1, \\dots, B-1`!"
        )
    if has_exact:
        step10_extra.append(
            f"EXACT OCCUPANCY RESOLVENT JACOBIAN OBLIGATION: Explicitly write `f_n^*(s) = d_{{\\pi_n,\\gamma}}(s)/{dyn_q_tag}(s)` "
            "with `d_{\\pi_n,\\gamma}^\\top = (1-\\gamma)p_0^\\top(I - \\gamma P_{\\pi_n})^{-1}` AND its Stein linear-response "
            "resolvent derivative `\\frac{\\partial f_n^*}{\\partial m_{\\pi,n}}` inside the Jacobian matrix `A_n`!"
        )
        if spec.has_tracked_beta and spec.objective == "J":
            step10_extra.append(
                r"Differentiate the denominator at fixed target field: "
                r"\partial_{m_\mu} f^*=-\operatorname{diag}(f^*/q_\mu)\partial_{m_\mu}q_\mu. "
                r"Use the current pre-batch behavior field, retaining both policy cross blocks."
            )
    if spec.behavior in ("B", "T", "D"):
        beh_field_var = "m_{\\pi,n}" if spec.behavior == "B" else "m_{\\mu,n}"
        kernel_policy = r"\mu" if spec.behavior in ("T", "D") else r"\pi"
        beh_kern_deriv = (
            "\\frac{\\partial P_{\\mu_n}}{\\partial m_{\\pi,n}} = (1-\\varepsilon)\\frac{\\partial P_{\\pi_n}}{\\partial m_{\\pi,n}}"
            if spec.behavior == "B"
            else "\\frac{\\partial P_{\\mu_n}}{\\partial m_{\\mu,n}}"
        )
        interest_deriv_note = (
            f", AND the dynamic interest sensitivity `\\frac{{\\partial {dyn_i_tag}}}{{\\partial {beh_field_var}}} = -\\frac{{(1-\\gamma)p_0}}{{{dyn_q_tag}^2}}\\odot\\frac{{\\partial {dyn_q_tag}}}{{\\partial {beh_field_var}}}` in the `\\eta` block of `A_n`"
            if (spec.objective == "J" and spec.has_learned_eta)
            else ""
        )
        step10_extra.append(
            f"DYNAMIC BEHAVIOR KERNEL & STEIN JACOBIAN OBLIGATION: Explicitly include BOTH (a) the per-step update of `({dyn_P_tag}, {dyn_q_tag})` "
            f"from the current macroscopic policy field `(\\bar{{m}}_{{{kernel_policy},n}}^{{\\mathrm{{macro}}}}, v_{{{kernel_policy},n}}^{{\\mathrm{{macro}}}})`, AND "
            f"(b) the dynamic behavior Stein linear-response Jacobian terms `{beh_kern_deriv}` and stationary distribution derivative "
            f"`\\frac{{\\partial {dyn_q_tag}}}{{\\partial {beh_field_var}}}` (from differentiating `(I - {dyn_P_tag}^\\top + \\frac{{1}}{{S}}\\mathbf{{1}}\\mathbf{{1}}^\\top){dyn_q_tag} = p_0`)"
            f"{interest_deriv_note} inside the Jacobian matrix `A_n`!"
        )

    return [
        step01,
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
                f"and exact configuration forces F_{{n,b}}^w (with k_c = {kc_s}), F_{{n,b}}^\\pi (with k_a = {ka_s} and 1/\\sigma_\\pi^2)"
                + (", and F_{n,b}^\\eta = i(s'_{n,b}) + \\gamma\\rho_{n,b}f_{\\eta,n}(s_{n,b}) - f_{\\eta,n}(s'_{n,b})." if spec.has_learned_eta else ".")
            ),
            structural_obligations=(
                "Write explicit Dirac delta factors `\\delta(...)` for every active parameter vector update and every local projected field.",
                f"Define exact scaled couplings `c_w = \\eta_w/(B\\sqrt{{N}})`, `c_\\pi = \\eta_\\pi/(B\\sqrt{{M}})`"
                + (", `c_y = \\eta_y/(B\\sqrt{N})`" if spec.has_aux_y else "")
                + (", `c_\\eta = \\eta_f/(B\\sqrt{M})`" if spec.has_learned_eta else "") + ".",
                f"Write explicit per-step forces using exact `k_c = {kc_s}` and `k_a = {ka_s}` (with `1/\\sigma_\\pi^2` in `F_{{n,b}}^\\pi`).",
            ) + extra_oblig,
            required_wls_assertions=("step02_td_residual_decomp", "step02_force_and_coupling_scaling"),
            wls_assertion_specs={
                "step02_td_residual_decomp": "Verify high-dimensional TD residual projection `(wR*phis)/Sqrt[Ndim] + gamma*(wn*phisp)/Sqrt[Ndim] - (wn*phis)/Sqrt[Ndim] == ((wR - wn)*phis + gamma*wn*phisp)/Sqrt[Ndim]`.",
                "step02_force_and_coupling_scaling": "Verify batch coupling & active-sector force factorization (including `1/sigpi^2` in actor force `Fpi`, `kw = Sqrt[Bbatch]*cw`, and learned/auxiliary sector force if active, without trivial `A - A`).",
            },
            required_lean_theorem=f"{clow}_step02_dirac_embedding_and_td_decomp",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def dirac_eval {Y : Type*} (target : Y) (G : Y → ℝ) : ℝ := G target
theorem eq06_dirac_embedding_elimination {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
  dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
def proj_V (N : ℕ) (phi : ℕ → Vec) (w : Vec) (s : ℕ) : ℝ := (Real.sqrt (N : ℝ))⁻¹ * dot N w (phi s)
theorem eq03_v0001_td_residual_decomp (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ) :
  proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
  (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
def force_pi (sig_pi rho Delta R_act : ℝ) : ℝ := rho * Delta * R_act / (sig_pi ^ 2)
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_step02_dirac_embedding_and_td_decomp` in `namespace {cid}Cert` establishing nested "
                "multi-constraint `dirac_eval` elimination, exact `proj_V` TD residual decomposition, and active-sector force/residual "
                "algebraic factorization (including `1 / sig_pi ^ 2` actor scaling and learned residual decomposition when applicable)."
            ),
            required_coq_theorem=f"{clow}_step02_dirac_embedding_and_td_decomp",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Definition dirac_eval {Y : Type} (target : Y) (G : Y -> R) : R := G target.
   Theorem eq06_dirac_embedding_elimination : forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R),
     dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1).
   Definition proj_V (N : nat) (phi : nat -> Vec) (w : Vec) (s : nat) : R.
   Definition force_pi (sig_pi rho Delta R_act : R) : R := rho * Delta * R_act / (sig_pi ^ 2).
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
                + ") and factorize the total Fourier action into feature-independent kinematic action \\mathcal{S}_{\\mathrm{kin}} "
                "plus linear random-feature currents coupling \\phi(s_{n,b}), \\phi(s'_{n,b}), \\psi(s_{n,b})"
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
                    "and `fhat*(flsp - (1 + invSM*Xneta*psisp))` when learned, and `Xhaty*(Xnexty - Xny - cy*Fy*phis)` when G2/TC) and verify "
                    "`Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis"
                    + (" + Jpsip*psisp" if spec.has_learned_eta else "")
                    + ")] == 0`."
                ),
            },
            required_lean_theorem=f"{clow}_step03_multi_iteration_fourier_split",
            lean_foundation_api_header=step03_lean_h,
            lean_proof_goal_spec=step03_goal,
            required_coq_theorem=f"{clow}_step03_multi_iteration_fourier_split",
            coq_foundation_api_header=step03_coq_h,
            coq_proof_goal_spec=step03_goal,
        ),
        StepContract(
            step_index=4,
            step_code="Step04",
            slot_key="SLOT_STEP_04",
            title=f"Step 4: High-Dimensional Quenched Feature Gaussian Average & Bilinear Action S_GA ({cid})",
            math_objective=(
                "Use the effective Gaussian field law for the high-dimensional feature currents. "
                "Derive the bilinear action from E[exp(i J^T g)] = exp(-1/2 J^T K J)."
            ),
            structural_obligations=(
                _FEATURE_GRAM,
                r"State the quadratic action \mathcal{S}_{\mathrm{GA}} across all active feature currents from Step 3.",
            ) + extra_oblig,
            required_wls_assertions=("step04_gaussian_fourier_mgf", "step04_bilinear_current_expansion"),
            wls_assertion_specs={
                "step04_gaussian_fourier_mgf": "DeclarePositive[\"Kvar\"]; evaluate Integrate[(1/Sqrt[2*Pi*Kvar])*Exp[-g^2/(2*Kvar) + I*Jcurr*g], {g, -Infinity, Infinity}] and verify Exp[-Kvar*Jcurr^2/2].",
                "step04_bilinear_current_expansion": "Write `Scompact` as `-(1/2)` times the quadratic Gram form of `J1, J2, J3` (plus `J4` if learned) and write out the explicit polynomial sum `Sexplicit` (NEVER `Expand[Scompact]`!) and assert `Simplify[Scompact - Sexplicit] == 0`.",
            },
            required_lean_theorem=f"{clow}_step04_gaussian_bilinear_expansion",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure KernelBlocks where (mat_pp : Mat) (mat_pp' : Mat) (mat_p'p' : Mat) (mat_ppsi : Mat) (mat_p'psi : Mat) (mat_ss : Mat)
def blin (D1 D2 : ℕ) (A : Mat) (u v : Vec) : ℝ := sumN D1 (fun i => sumN D2 (fun j => u i * A i j * v j))
def mat_mul_gram (_D K_dim : ℕ) (L_mat : Mat) : Mat := fun i j => sumN K_dim (fun k => L_mat i k * L_mat j k)
def quad_form (D : ℕ) (K_cov : Mat) (q : Vec) : ℝ := sumN D (fun i => sumN D (fun j => q i * K_cov i j * q j))
def S_GA_compact_LHS (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) : ℝ
def S_GA_expanded_RHS (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) : ℝ
theorem eq08_gaussian_factor_quadratic_identity (D K_dim : ℕ) (L_mat : Mat) (q : Vec) :
  -(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) = -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
theorem eq10_post_feature_average_36_term_expansion (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3)
  (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i) (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
""",
            lean_proof_goal_spec=f"Prove {clow}_step04_gaussian_bilinear_expansion in namespace {cid}Cert. " + _FEATURE_PROOF,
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
            coq_proof_goal_spec=f"Prove {clow}_step04_gaussian_bilinear_expansion. " + _FEATURE_PROOF,
        ),
        StepContract(
            step_index=5,
            step_code="Step05",
            slot_key="SLOT_STEP_05",
            title=f"Step 5: Multi-Sector Collective DMFT Order Parameters (H, U, Q) & Quadratic Multiplier Scaling ({cid})",
            math_objective=(
                f"Group all post-feature-averaged bilinear terms from Step 4 into collective macroscopic order parameters: "
                f"path overlaps H, responses U and kernel-weighted Q across the active sectors "
                f"\\{{{sec_str}\\}}, explicitly exhibiting quadratic multiplier scaling "
                f"(k_c = {kc_s}, k_a = {ka_s} -> k_c^2, k_c k_a, k_a^2)."
            ),
            structural_obligations=(
                _FORCE_MOMENTS,
                r"Define H_{ij}, U_{ai}, Q^{path}_{ac} and the same-sample force product Q^{(1)}_{ac,n} explicitly.",
                f"Span ALL active sectors `a, c \\in \\{{{sec_str}\\}}` in `Q_{{ac,n}}` and explicitly show quadratic multiplier scaling `(k_c)^2`, `k_c k_a`, `(k_a)^2`!",
            ) + extra_oblig,
            required_wls_assertions=("step05_op_grouping_identity", "step05_quadratic_multiplier_Q_blocks"),
            wls_assertion_specs={
                "step05_op_grouping_identity": "Verify exact polynomial equality between the bilinear current action `Scompact` and the order-parameter grouped form `Sgrouped` in `(HDD, HDt, Htt, UwD, ..., Qww, Qpp, Qwp)`.",
                "step05_quadratic_multiplier_Q_blocks": (
                    "Verify that substituting `Fw = kc*Gw`, `Fpi = ka*Gpi` (+ `Feta = epsf` if learned, + `Fy` if G2/TC) into the conjugate noise quadratic form "
                    "explicitly produces quadratic factors `kc^2 * Gw^2`, `kc * ka * Gw * Gpi`, `ka^2 * Gpi^2` (MUST retain `ka^2` on actor block!)."
                ),
            },
            required_lean_theorem=f"{clow}_step05_grouped_order_parameters",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def h_DD (N : ℕ) (KB : KernelBlocks) (inv_N gamma : ℝ) (w_R w : Vec) : ℝ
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
theorem eq38_learned_4sector_coupled_second_moment_expansion
  (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ) (hsp2 : sig_pi2 ≠ 0) :
  let eps_f := (i_sp - f_sp) + gamma * rho * f_s
  let h_w := eta_w * kc_v * rho * delta; let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act; let h_eta := eta_f * eps_f
  (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
  (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
  (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))
""",
            lean_proof_goal_spec=f"Prove {clow}_step05_grouped_order_parameters in namespace {cid}Cert. " + _force_proof(spec),
            required_coq_theorem=f"{clow}_step05_grouped_order_parameters",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq11_S_GA_grouped_by_order_parameters (N M : nat) (KB : KernelBlocks)
     (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R) (w_R : Vec) (X Xhat : Param3) :
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).
   Theorem eq38_learned_4sector_coupled_second_moment_expansion (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R) :
     sig_pi2 <> 0 ->
     let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
     let h_w := eta_w * kc_v * rho * delta in let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in let h_eta := eta_f * eps_f in
     (h_eta^2 = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2))) /\\
     (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s)) /\\
     (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s)). *)
""",
            coq_proof_goal_spec=f"Prove {clow}_step05_grouped_order_parameters. " + _force_proof(spec),
        ),
        _path_action_contract(spec),
        StepContract(
            step_index=7,
            step_code="Step07",
            slot_key="SLOT_STEP_07",
            title=f"Step 7: Saddle-Point Stationarity, MSRJD Causal Vanishing & Kernel-Span Reduction ({cid})",
            math_objective=(
                f"Apply variational stationarity \\delta\\mathcal{{S}}_{{\\mathrm{{macro}}}}/\\delta\\Lambda = 0 and "
                f"\\delta\\mathcal{{S}}_{{\\mathrm{{macro}}}}/\\delta\\mathcal{{O}} = 0 together with MSRJD causal unit normalization Z[0] = 1 "
                f"to prove the equal-time U_{{a,u,n}}^* = 0, \\Lambda_{{H,n}}^* = 0, \\Lambda_{{Q,n}}^* = 0, and \\mathcal{{S}}_{{\\mathrm{{pair}}}}^* = 0, "
                f"using S coefficients c_{{a,n}} \\in \\mathbb{{R}}^S per movable sector ({mov_str}) modulo its Gram nullspace."
            ),
            structural_obligations=(
                "Prove `U_{a,u,n}^* = 0` at equal times, `\\Lambda_{H,n}^* = 0`, `\\Lambda_{Q,n}^* = 0`, and `\\mathcal{S}_{\\mathrm{pair}}^* = 0`.",
                f"State the forward kernel-span charge projection (`V_{{w,n}} = K_\\phi c_{{w,n}}`, `{_policy_charge_projection(spec)}`"
                + (", `f_{\\eta,n} = 1 + K_\\psi c_{\\eta,n}`" if spec.has_learned_eta else "")
                + f") using `{n_mov}S` ambient coefficient entries.",
            ),
            required_wls_assertions=("step07_variational_gateaux_diff", "step07_causal_kernel_span_projection"),
            wls_assertion_specs={
                "step07_variational_gateaux_diff": "Differentiate `SpairLt + SACLt + StrajLt` with respect to perturbation parameter `t` via `D[..., t] /. t -> 0` and assert equality with `(Bbatch/2)*dLH*(H - hval) + Bbatch*dLU*(U - rval) + (Bbatch/2)*dLQ*(Q - Fsq)`.",
                "step07_causal_kernel_span_projection": "Verify 2x2 matrix kernel-span projection `wVec = (1/Sqrt[Ndim])*Dot[Transpose[PhiM], cwVec]; VwLHS = (1/Sqrt[Ndim])*Dot[PhiM, wVec]; Kphi = (1/Ndim)*Dot[PhiM, Transpose[PhiM]]; AssertZero[..., Simplify[VwLHS - Dot[Kphi, cwVec]]]`.",
            },
            required_lean_theorem=f"{clow}_step07_causal_saddle_reduction",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def zero_U_OP (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ) : CollectiveOP
def zero_LQ_LH_Conj (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) : ConjugateOP
def gram_from_Phi (N : ℕ) (inv_N : ℝ) (Phi : Mat) : Mat := fun s t => inv_N * sumN N (fun j => Phi s j * Phi t j)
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
            lean_proof_goal_spec=f"Prove `theorem {clow}_step07_causal_saddle_reduction` in `namespace {cid}Cert` proving causal trajectory reduction and `S_collective_pair = 0` (`eq16`).",
            required_coq_theorem=f"{clow}_step07_causal_saddle_reduction",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution.
   Definition zero_U_OP (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R) : CollectiveOP.
   Definition zero_LQ_LH_Conj (LUwd LUwt LUpd LUpt LUmd LUmt : R) : ConjugateOP.
   Definition gram_from_Phi (N : nat) (inv_N : R) (Phi : Mat) : Mat := fun s t => inv_N * sumN N (fun j => Phi s j * Phi t j).
   Theorem eq16_causal_saddle_traj_and_susceptibility_reduction (N M : nat) (KB : KernelBlocks)
     (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
     (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R) (LUwd LUwt LUpd LUpt LUmd LUmt : R) (w_R : Vec) (X Xhat : Param3) :
     let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
     let L0  := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
     S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 = - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt) /\\
     S_collective_pair B_r OP0 L0 = 0 /\\
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
       - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
              + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
              + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
       - (1 / 2) * (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                  + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                  + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)). *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step07_causal_saddle_reduction` certifying causal MSRJD saddle reduction and `S_collective_pair = 0` (`eq16`).",
        ),
        StepContract(
            step_index=8,
            step_code="Step08",
            slot_key="SLOT_STEP_08",
            title=f"Step 8: Dual Hubbard-Stratonovich Transformations & Multi-Sector Effective Langevin Dynamics ({cid})",
            math_objective=(
                r"Use the local Gaussian field law BEFORE weighting by the joint transition kernel. "
                r"For a fixed test edge (s,a,s') the TD error and policy gap are affine functions "
                r"of the Gaussian parameter fields with the sampled reward as a shift. "
                r"Complete the square in the two-dimensional Fourier block, then in the centered "
                r"batch-force characteristic function. Keep the original path law in all averages."
            ),
            structural_obligations=(
                r"At fixed test arguments give the affine map and its pushforward "
                r"\mathcal{N}(\mu_n,C_n). A singular covariance is allowed (e.g. n=0). "
                r"Use the inverse only on a nonsingular Gaussian block. "
                r"The Gaussian base measure at fixed arguments is not a posterior given a realized path.",
                r"Use X'=LX+G. Conditional on the pre-batch variables, "
                r"D_n^{\mathrm{HST}}=\operatorname{Cov}(G\mid X,\text{initial state}) "
                r"with G centered on its conditional mean. Use identical conditioning for mean and covariance. "
                r"Use the corresponding phase or state mixture when present. Under the Gaussian closure "
                r"give the centered Langevin representation with noise \zeta_n^{\mathrm{HST}}. "
                r"The response fields enter a Fourier phase, not an extra deterministic constraint. "
                r"Include all batch index pairs and give zero noise in deterministic tracking blocks.",
            ),
            required_wls_assertions=("step08_2x2_hst_completion", "step08_langevin_phase_grouping"),
            wls_assertion_specs={
                "step08_2x2_hst_completion": "Compute `quadInv = (Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]]` for `Hmat = {{Hdd, Hdt}, {Hdt, Htt}}` and `uVec = {{uD}, {utau}}`, and assert equality with `(Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]`.",
                "step08_langevin_phase_grouping": "Verify multi-sector linear response phase grouping `sum_a Xhata*(Xnexta - Xna) - sum_a Xhata*Drifta - sum_a Xhata*zetaa == sum_a Xhata*(Xnexta - (Xna + Drifta + zetaa))` across ALL active sectors (including `Xhateta` if learned, `Xhaty` if G2/TC).",
            },
            required_lean_theorem=f"{clow}_step08_dual_hst_and_langevin_grouping",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq17_traj_2d_fourier_hst_completion_of_squares (Hdd Hdt Htt uD utau yD ytau : ℝ) (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
  let detH := Hdd * Htt - Hdt ^ 2; let aD := (Htt * uD - Hdt * utau) / detH; let atau := (-Hdt * uD + Hdd * utau) / detH
  (-(1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                 - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
     - (1 / 2) * (uD * aD + utau * atau) =
     -(1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) ∧
  (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau = yD * uD + ytau * utau) ∧
  (-(1 / 2) * (uD * aD + utau * atau) = -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
""" + hst_lean_h,
            lean_proof_goal_spec=f"Prove `theorem {clow}_step08_dual_hst_and_langevin_grouping` in `namespace {cid}Cert` combining 2D HST quadratic inversion (`eq17`) and {hst_goal_tag}.",
            required_coq_theorem=f"{clow}_step08_dual_hst_and_langevin_grouping",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step07_08_Saddle_Causality_HST Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq17_traj_2d_fourier_hst_completion_of_squares (Hdd Hdt Htt uD utau yD ytau : R) :
     let detH := Hdd * Htt - Hdt^2 in detH <> 0 ->
     let aD := (Htt * uD - Hdt * utau) / detH in let atau := (-Hdt * uD + Hdd * utau) / detH in
     (- (1 / 2) * ((Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2) - (Hdd * aD^2 + 2 * Hdt * aD * atau + Htt * atau^2)) - (1 / 2) * (uD * aD + utau * atau) =
      - (1 / 2) * (Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2)) /\\
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau = yD * uD + ytau * utau) /\\
     (- (1 / 2) * (uD * aD + utau * atau) = - (1 / (2 * detH)) * (Htt * uD^2 - 2 * Hdt * uD * utau + Hdd * utau^2)). *)
""" + hst_coq_h,
            coq_proof_goal_spec=f"Prove `Theorem {clow}_step08_dual_hst_and_langevin_grouping` combining `eq17_traj_2d_fourier_hst_completion_of_squares` and {hst_goal_tag}.",
        ),
        step09,
        StepContract(
            step_index=10,
            step_code="Step10",
            slot_key="SLOT_STEP_10",
            title=f"Step 10: Closed Macroscopic Dynamical & Microscopic Noise Covariance Evolution Equations ({cid})",
            math_objective=(
                f"Close the DMFT derivation across ALL active movable charge sectors a,b \\in \\{{{mov_str}\\}} "
                f"(charge dimension D_span = {n_mov}S = {n_mov * 128} at S=128) and land explicitly on two self-contained, clearly labeled equations: "
                "(I) Closed Macroscopic Dynamical Evolution Equation for \\bar{X}_{n+1}^{\\mathrm{macro}} (and macroscopic field \\bar{m}_{n+1}^{\\mathrm{macro}} / charge mean \\bar{c}_{n+1}^{\\mathrm{macro}}), and "
                "(II) Microscopic Noise Covariance Matrix Evolution Equation for P_n = \\Cov(\\sqrt{N}(X_n - \\bar{X}_n)): "
                "P_{n+1}^{\\mathrm{macro}} = A_{\\mathrm{dyn},n} P_n^{\\mathrm{macro}} A_{\\mathrm{dyn},n}^\\top + \\Sigma_{n,\\mathrm{step}}^{\\mathrm{macro}} "
                "(with A_{\\mathrm{dyn},n} = I + A_n and the sampling-specific residual derived from the full batch covariance), "
                "explicitly listing sector blocks, two-phase / state-conditional total-covariance assembly, and Gram-Frobenius trace isometry."
            ),
            structural_obligations=(
                "EXPLICIT DUAL CORE EQUATION #1: Label `\\textbf{(I) Closed Macroscopic Dynamical Evolution Equation:}` and give `\\bar{X}_{n+1}^{\\mathrm{macro}} = \\bar{X}_n^{\\mathrm{macro}} + \\bar{b}_n(\\bar{m}_n^{\\mathrm{macro}}, C_n^{\\mathrm{macro}})` (alongside `\\bar{m}_{n+1}^{\\mathrm{macro}}` / `\\bar{c}_{n+1}^{\\mathrm{macro}}`).",
                r"Label \textbf{(II) Microscopic Noise Covariance Matrix Evolution Equation:} for P_n=\operatorname{Cov}(\sqrt{N}(X_n-\bar{X}_n)). "
                r"Write P_{n+1}^{\mathrm{macro}}=(I+A_n)P_n^{\mathrm{macro}}(I+A_n)^\top+\Sigma_{n,\mathrm{step}}^{\mathrm{macro}} "
                r"and specify the active blocks of A_n and \Sigma_{n,\mathrm{step}}^{\mathrm{macro}}.",
                "Assemble V_{c,n} by total covariance over all S states and any phase, with weights p_{\\sigma,n}(s), means \\mu_{\\sigma,n}(s) and covariances W_{\\sigma,n}(s). Use V_{ab,n}=N[V_{c,n}]_{ab} in the multi-sector Gram-Frobenius trace isometry `\\|P_{ab,n}^{\\mathrm{macro}}\\|_F^2 = \\tr(K_a V_{ab,n} K_b V_{ab,n}^\\top)` across `a, b \\in \\{" + mov_str + "\\}`.",
            ) + tuple(step10_extra) + extra_oblig,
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
                **({
                    "step10_batch_B_noise_equivalence": (
                        "Use the following WLS names and 2x2 policy block. " +
                        ("Lmat={{1-pull,pull},{rate,1-rate}}, where pull denotes etaPi*lambda. "
                         if spec.behavior == "D" else "Lmat={{1,0},{rate,1-rate}}. ") +
                        "Keep the rates symbolic. Write Vmat, Ddiag and Doff as symmetric 2x2 matrices, "
                        "each with three distinct free entries. Cxg is an unrestricted 2x2 cross covariance "
                        "with four independent entries. All 13 covariance symbols are distinct. "
                        "Ddiag averages diagonal covariances of g_b, Doff averages ordered distinct pairs. "
                        "Set Dgg=(Ddiag+(Bbatch-1)*Doff)/Bbatch. Explicitly write Umat (2x4, rows of Lmat followed "
                        "by rows of the identity) and joint (4x4 with blocks Vmat, Cxg, Transpose[Cxg], Dgg) "
                        "as nested lists using the same entries and e.g. Dgg[[1,2]]. Use only Dot and Transpose. "
                        "Set PnextForm1=Dot[Umat,joint,Transpose[Umat]] and independently write "
                        "PnextForm2=Dot[Lmat,Vmat,Transpose[Lmat]]+Dot[Lmat,Cxg]+Transpose[Dot[Lmat,Cxg]]+Dgg. "
                        "Use AssertZero with Simplify[PnextForm1-PnextForm2]. "
                        "The generic identity specializes to zero random behavior force in the derivation."
                    ),
                    "step10_noise_matrix_symmetry": (
                        "Use Simplify[Transpose[PnextForm2]-PnextForm2] with the same tracked batch expression."
                    ),
                    "step10_online_B1_reduction": (
                        "Define online=Dot[Lmat,Vmat,Transpose[Lmat]]+Dot[Lmat,Cxg]+Transpose[Dot[Lmat,Cxg]]+Ddiag, "
                        "where Ddiag is centered by the random update mean alone. "
                        "Use Simplify[(PnextForm2 /. {Bbatch -> 1})-online]."
                    ),
                } if spec.has_tracked_beta else {}),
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
theorem eq45_closed_canonical_covariance_lyapunov_symmetry (D : ℕ) (P A_dyn Sigma_step : Mat) (i k : ℕ)
  (hi : i < D) (hk : k < D) (hsymP : ∀ r s, r < D → s < D → P r s = P s r) (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r) :
  let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step
  mat_trans P_next i k = P_next i k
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
                "(1) Batch-B algebraic identity (`eq30`) in its special independent linearized case, "
                "(2) Formal matrix symmetry of `A_dyn P A_dyn^T + Sigma_step` (`eq45`), "
                "(3) Two-phase state-conditional law of total covariance (`eq34`), and "
                "(4) Intra-batch B-step Markov bridge quadratic telescoping (`eq37`). "
                "For tracking, specialize the carried term to L X and the summands to g_b/B, "
                "then center the increment separately to retain both cross-covariances."
            ),
            required_coq_theorem=f"{clow}_step10_closed_macro_evolution_and_symmetry",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Imports:
   From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq30_macroscopic_noise_covariance_evolution_equivalence (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat) :
     (0 < B)%nat -> (i < D)%nat -> (k < D)%nat ->
     (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
     let B_r := INR B in let R_mat := mat_mul D P (mat_trans A) in let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbT := mat_outer bbar bbar in let I_p_A := mat_add mat_id A in let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\\
     (B = 1%nat -> mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k).
   Theorem eq45_closed_canonical_covariance_lyapunov_symmetry :
     forall D P A_dyn Sigma_step i k, (i < D)%nat -> (k < D)%nat ->
       (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
       (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
       let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
       mat_trans P_next i k = P_next i k.
   Theorem eq32_highdim_frobenius_gram_isometry (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat) :
     let P1 := span_cov S_cnt N inv_N Phi M1 in let P2 := span_cov S_cnt N inv_N Phi M2 in let K := gram_from_Phi N inv_N Phi in
     frob_inner N P1 P2 = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))).
   Theorem eq34_two_phase_state_conditional_total_covariance (S_cnt : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat) (i k : nat) :
     sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
     let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))).
   Theorem eq37_markov_intra_batch_forward_backward_bridge_identity (B : nat) (c_start : Vec) (h_step : nat -> Vec) (i j : nat) :
     let C_B := acc_prefix B h_step in
     (c_start i + C_B i) * (c_start j + C_B j) =
     c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
     sumN B (fun k => acc_prefix k h_step i * h_step k j + h_step k i * acc_prefix k h_step j + h_step k i * h_step k j). *)
""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_step10_closed_macro_evolution_and_symmetry` combining `eq30_macroscopic_noise_covariance_evolution_equivalence`, "
                "`eq45_closed_canonical_covariance_lyapunov_symmetry`, `eq34_two_phase_state_conditional_total_covariance`, "
                "`eq37_markov_intra_batch_forward_backward_bridge_identity`, and `eq32_highdim_frobenius_gram_isometry`. "
                "Use eq30 only as a separate independent linearized identity. For tracking use eq37 "
                "with c_start=L X and h_step=g_b/B and center the increment separately."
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
    mov_str = movable_charge_sector_latex_list(spec)
    n_sec = len(spec.active_sectors)
    is_beh_B = spec.behavior == "B"
    has_exact = "exact" in (spec.kc, spec.ka)
    dyn_q_tag = "q_{\\mu_n}" if spec.behavior in ("B", "T", "D") else "q_\\mu"
    dyn_P_tag = "P_{\\mu_n}" if spec.behavior in ("B", "T", "D") else "P_\\mu"
    dyn_i_tag = "i_n" if spec.behavior in ("B", "T", "D") else "i"
    dyn_i_tag = "i_n" if spec.behavior in ("B", "T", "D") else "i"

    fgf_lean_h, fgf_coq_h, fgf_goal_tag = _fgf_sector_headers(spec)
    wls_src_rule = "Jw -> 0, Jpi -> 0, Jmu -> 0" + (", Jy -> 0" if spec.has_aux_y else "") + (", Jeta -> 0" if spec.has_learned_eta else "")
    wls_src_phase = "Jw*wn + Jpi*thpin + Jmu*thmun" + (" + Jy*yn" if spec.has_aux_y else "") + (" + Jeta*etan" if spec.has_learned_eta else "")

    extra_ngq_oblig: List[str] = []
    if spec.has_learned_eta:
        extra_ngq_oblig.append(
            "MUST carry the 4th active learned-multiplier sector `\\eta_n \\in \\mathbb{R}^M` (`f_{\\eta,n}(s) = 1 + \\eta_n^\\top\\psi(s)/\\sqrt{M}`). "
        )
    if spec.has_aux_y:
        extra_ngq_oblig.append("MUST carry the auxiliary G2/TC critic sector `y_n \\in \\mathbb{R}^N`.")
    if has_exact:
        extra_ngq_oblig.append(f"MUST preserve current-policy analytical occupancy ratio `f_n^*(s) = d_{{\\pi_n,\\gamma}}(s)/{dyn_q_tag}(s)`.")
    if spec.behavior in ("B", "T", "D"):
        extra_ngq_oblig.append(f"MUST update dynamic `{dyn_P_tag}`, `{dyn_q_tag}`, and `{dyn_i_tag}(s)` at every outer step `n`.")
    if spec.behavior == "D":
        extra_ngq_oblig.append(_D_COUPLING)
    extra_oblig = tuple(extra_ngq_oblig)

    # Step 1 (NGQ Behavior B vs A/T/D)
    if is_beh_B:
        ngq_step01 = StepContract(
            step_index=1,
            step_code="Step01",
            slot_key="SLOT_STEP_01",
            title=f"Step 1: Dynamic Mixture Markov + Emphatic Trace Path FGF Z[J] & 4/3 Bound ({cid})",
            math_objective=(
                f"Construct the path-space MSRJD Field Generating Functional Z[J] across active sectors ({sec_str}) "
                f"over the dynamic varepsilon-mixture Markov chain P_{{\\mu_n}} = (1-\\varepsilon)P_{{\\pi_n}} + \\varepsilon P_{{\\mu_0}} "
                f"and Kesten emphatic trace recursion F_{{n,b+1}} = i_n(s'_{{n,b}}) + \\gamma\\rho_{{n,b}}F_{{n,b}}, proving Z[0] = 1, "
                f"dynamic mixture mass conservation, and tight ratio bound 0 < \\rho_{{n,b}} \\le 1/(1-\\varepsilon) = 4/3."
            ),
            structural_obligations=(
                f"Include sources for all active sectors ({sec_str}) in `Z[J]` and state `Z[0] = 1`.",
                "State dynamic mixture kernel `P_{\\mu_n} = (1-\\varepsilon)P_{\\pi_n} + \\varepsilon P_{\\mu_0}`, stationary `q_{\\mu_n}`, trace recursion `F_{n,b+1} = i_n(s'_{n,b}) + \\gamma\\rho_{n,b}F_{n,b}`, and tight mixture bound `0 < \\rho_{n,b} \\le \\frac{1}{1-\\varepsilon} = \\frac{4}{3}` (NEVER write `1/\\varepsilon` or `4`!).",
            ) + extra_oblig,
            required_wls_assertions=("ngq_step01_markov_mass_conservation", "ngq_step01_fgf_zero_norm", "ngq_step01_mixture_4_3_bound"),
            wls_assertion_specs={
                "ngq_step01_markov_mass_conservation": "Verify 2-state convex mixture row-stochastic Markov step `pNext0 + pNext1 - (p0 + p1) == 0` under `Pmix = (1 - epsmix)*Ppi + epsmix*Pmu0`.",
                "ngq_step01_fgf_zero_norm": f"Define `Zsrc = Exp[{wls_src_phase}] /. {{{wls_src_rule}}}` and assert `Zsrc - 1 == 0`.",
                "ngq_step01_mixture_4_3_bound": "Verify `(1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix)) - epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix)) == 0` (at `epsmix = 1/4`, `1/(1 - 1/4) == 4/3`).",
            },
            required_lean_theorem=f"{clow}_ngq_step01_markov_trace_fgf",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + fgf_lean_h + """def gauss_pdf (m sig x : ℝ) : ℝ
def mu_mix_pdf (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ
def rho_mix_from_densities (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) : ℝ
def likelihood_pi_over_mu0 (sig_pi sig_mu0 R_pi R_mu0 : ℝ) : ℝ
def rho_mix_rational (eps L_ratio : ℝ) : ℝ
def P_mix_kernel (eps : ℝ) (P_pi P_mu0 : ℕ → ℕ → ℝ) (s sp : ℕ) : ℝ
theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound
  (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
  let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
  let pi_val  := gauss_pdf m_pi sig_pi a
  let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
  let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
  (rho_val = rho_mix_rational eps L_ratio) ∧ (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
  ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧ (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val)
theorem eq44_dynamic_mixture_markov_kernel_mass_conservation
  (S_cnt : ℕ) (eps : ℝ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
  (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
  (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
  (hp : sumN S_cnt p_cur = 1) :
  (∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
  sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step01_markov_trace_fgf` combining {fgf_goal_tag}, `eq44_dynamic_mixture_markov_kernel_mass_conservation`, and `eq43_behavior_B_mixture_importance_ratio_and_tight_bound`.",
            required_coq_theorem=f"{clow}_ngq_step01_markov_trace_fgf",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + fgf_coq_h + """(* In V0001DMFT.Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch:
   Theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound (eps m_pi m_mu0 sig_pi sig_mu0 a : R) :
     0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
     let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val  := gauss_pdf m_pi sig_pi a in
     let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\\ (0 < rho_val /\\ rho_val <= 1 / (1 - eps)) /\\
     (1 / (1 - (1 / 4)) = 4 / 3) /\\ (mu_val * rho_val = pi_val /\\ mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val).
   Theorem eq44_dynamic_mixture_markov_kernel_mass_conservation (S_cnt : nat) (eps : R) (p_cur : Vec) (P_pi P_mu0 : nat -> nat -> R) :
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
     sumN S_cnt p_cur = 1 ->
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1. *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step01_markov_trace_fgf` combining {fgf_goal_tag}, `eq44`, and `eq43`.",
        )
    else:
        ngq_step01 = StepContract(
            step_index=1,
            step_code="Step01",
            slot_key="SLOT_STEP_01",
            title=f"Step 1: Continuing/Rollout Markov + Emphatic Trace Path FGF Z[J] & Mass Conservation ({cid})",
            math_objective=f"Construct the path-space MSRJD Field Generating Functional Z[J] across active sectors ({sec_str}) over the coupled Markov chain and Kesten emphatic trace recursion F_{{n,b+1}} = {dyn_i_tag}(s'_{{n,b}}) + \\gamma\\rho_{{n,b}}F_{{n,b}}, proving Markov mass conservation and Z[0] = 1.",
            structural_obligations=(
                f"Include sources for all active sectors ({sec_str}) in `Z[J]` and state `Z[0] = 1`.",
                f"State Markov marginal mass conservation `\\sum_{{s'}} \\sum_s p_t(s) {dyn_P_tag}(s'|s) = 1` and trace recursion `F_{{n,b+1}} = {dyn_i_tag}(s'_{{n,b}}) + \\gamma\\rho_{{n,b}}F_{{n,b}}`.",
            ) + extra_oblig,
            required_wls_assertions=("ngq_step01_markov_mass_conservation", "ngq_step01_fgf_zero_norm"),
            wls_assertion_specs={
                "ngq_step01_markov_mass_conservation": "Verify 2-state general row-stochastic Markov step `pNext0 = p0*p00 + p1*(1 - p11); pNext1 = p0*(1 - p00) + p1*p11` conserves total mass `(pNext0 + pNext1) - (p0 + p1) == 0`.",
                "ngq_step01_fgf_zero_norm": f"Define `Zsrc = Exp[{wls_src_phase}] /. {{{wls_src_rule}}}` and assert `Zsrc - 1 == 0`.",
            },
            required_lean_theorem=f"{clow}_ngq_step01_markov_trace_fgf",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + fgf_lean_h,
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step01_markov_trace_fgf` in `namespace {cid}Cert` proving Markov marginal mass conservation (`sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1`) and {fgf_goal_tag}.",
            required_coq_theorem=f"{clow}_ngq_step01_markov_trace_fgf",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + fgf_coq_h + """(* Import: From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
   Theorem v0032_eq00_markov_marginal_mass_conservation : forall S_cnt p_cur P_mu,
     (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur. *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step01_markov_trace_fgf` proving Markov mass conservation and {fgf_goal_tag}.",
        )

    # Step 3 NGQ header (3-sector vs 4-sector)
    if n_sec == 4:
        ngq03_lean_h = LEAN_FOUNDATIONS_COMMON_HEADER + """-- MANDATORY 4-SECTOR FOURIER SPLIT (`Param4` — do NOT degrade to `Param3`!):
structure AuxFieldsB where
  Del_b : ℕ → ℝ
  tau_b : ℕ → ℝ
  Delhat_b : ℕ → ℝ
  tauhat_b : ℕ → ℝ
  Fw_b : ℕ → ℝ
  Fpi_b : ℕ → ℝ
  Fmu_b : ℕ → ℝ
def S_fourier_4sec_step_LHS (N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ) (phi psi feat4 : ℕ → Vec) (w_R : Vec) (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB) (F4_b fl4_b fhat4_b : ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ) : ℝ
def S_kin_4sec_step (N M D4 B : ℕ) (b_mu b_aux4 : ℝ) (Xn Xnext Xhat J_n : Param4) (aux : AuxFieldsB) (fl4_b fhat4_b : ℕ → ℝ) : ℝ
def S_feature_4sec_step (N M D4 B : ℕ) (gamma cw cpi cmu c4 : ℝ) (phi psi feat4 : ℕ → Vec) (w_R : Vec) (Xn Xhat : Param4) (aux : AuxFieldsB) (F4_b fhat4_b : ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ) : ℝ
theorem eq41_multi_iteration_fourier_4sec_split (L N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
  (phi psi feat4 : ℕ → ℕ → Vec) (w_R : Vec) (X_path Xhat_path J_path : ℕ → Param4) (aux_path : ℕ → AuxFieldsB)
  (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ → ℕ) :
  sumN L (fun n => S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) =
  sumN L (fun n => S_kin_4sec_step N M D4 B b_mu b_aux4 (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (fl4_path n) (fhat4_path n)) +
  sumN L (fun n => S_feature_4sec_step N M D4 B gamma cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n) (aux_path n) (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n))
"""
        ngq03_coq_h = COQ_FOUNDATIONS_COMMON_HEADER + """(* MANDATORY 4-SECTOR FOURIER SPLIT (`Param4` in Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch — do NOT degrade to `Param3`!):
   Record AuxFieldsB := mkAuxB { Del_b : nat -> R; tau_b : nat -> R; Delhat_b : nat -> R; tauhat_b : nat -> R; Fw_b : nat -> R; Fpi_b : nat -> R; Fmu_b : nat -> R }.
   Theorem eq41_multi_iteration_fourier_4sec_split :
     forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
            (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
            (X_path Xhat_path J_path : nat -> Param4) (aux_path : nat -> AuxFieldsB)
            (F4_path fl4_path fhat4_path : nat -> nat -> R) (s_of s_next_of s4_of : nat -> nat -> nat),
       sumN L (fun n => S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) =
       sumN L (fun n => S_kin_4sec_step N M D4 B b_mu b_aux4 (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (fl4_path n) (fhat4_path n)) +
       sumN L (fun n => S_feature_4sec_step N M D4 B gamma cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n) (aux_path n) (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)). *)"""
    else:
        ngq03_lean_h = LEAN_FOUNDATIONS_COMMON_HEADER + """structure AuxFieldsB where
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
theorem eq07b_multi_iteration_fourier_split (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ) (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
  (X_path Xhat_path J_path : ℕ → Param3) (aux_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ) :
  sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
  sumN L (fun n => S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
  sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))
"""
        ngq03_coq_h = COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step01_03_MicroFGF_Dirac_Fourier:
   Record AuxFieldsB := mkAuxB { Del_b : nat -> R; tau_b : nat -> R; Delhat_b : nat -> R; tauhat_b : nat -> R; Fw_b : nat -> R; Fpi_b : nat -> R; Fmu_b : nat -> R }.
   Theorem eq07b_multi_iteration_fourier_split :
     forall (L N M B : nat) (gamma b_mu cw cpi cmu : R) (phi psi : nat -> nat -> Vec) (w_R : Vec)
            (X_path Xhat_path J_path : nat -> Param3) (aux_path : nat -> AuxFieldsB) (s_of s_next_of : nat -> nat -> nat),
       sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
       sumN L (fun n => S_kin_src_aux_step N M B b_mu (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)) +
       sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)). *)"""

    # Step 9 NGQ (Behavior B vs A/T/D)
    if is_beh_B:
        ngq_step09 = StepContract(
            step_index=9,
            step_code="Step09",
            slot_key="SLOT_STEP_09",
            title=f"Step 9: Global 4/3 Mixture Ratio Bound, Pole Elimination & Batch-B Product Ceiling ({cid})",
            math_objective=(
                "Establish global uniform boundedness of the Behavior-B varepsilon-mixture importance ratio "
                "0 < \\rho_{n,b} = \\frac{L_{n,b}}{(1-\\varepsilon)L_{n,b}+\\varepsilon} \\le \\frac{1}{1-\\varepsilon} = \\frac{4}{3} "
                "across ALL (\\tau, a) \\in \\mathbb{R}^2 (eliminating both the Gaussian pole AND any need for compact |\\tau| \\le B_\\tau truncation!), "
                "yielding the batch-B product bound \\E_{\\nu_n^{(Q)}}[\\prod_{b=1}^B \\rho_{n,b}^2] \\le (1-\\varepsilon)^{-2B} = (4/3)^{2B} "
                "and bounded Kesten L2 growth factor \\gamma^2 \\E_{\\mu_n}[\\rho^2] \\le \\frac{\\gamma^2}{1-\\varepsilon}."
            ),
            structural_obligations=(
                "Prove global uniform bound `0 < \\rho_{n,b} \\le \\frac{1}{1-\\varepsilon} = \\frac{4}{3}` (NEVER write `1/\\varepsilon` or `4`, and NEVER write Behavior-A `\\exp(\\tau^2/h)`!).",
                "Write the batch-`B` product second-moment ceiling `(1-\\varepsilon)^{-2B} = (4/3)^{2B}` over the functional particle measure `\\nu_n^{(Q)}`.",
            ),
            required_wls_assertions=("ngq_step09_mixture_global_bound", "ngq_step09_canonical_4_3_product"),
            wls_assertion_specs={
                "ngq_step09_mixture_global_bound": "Declare `DeclarePositive[\"Lval\"]`; verify `(1/(1 - epsmix)) - Lval/((1 - epsmix)*Lval + epsmix) == epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix))`.",
                "ngq_step09_canonical_4_3_product": "Verify canonical `epsmix -> 1/4` batch-2 product ceiling `((1/(1 - epsmix))^4 /. {epsmix -> 1/4}) - (4/3)^4 == 0` (using symbolic `epsmix`).",
            },
            required_lean_theorem=f"{clow}_ngq_step09_compact_measure_pole_elimination",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound
  (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
  let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
  let pi_val  := gauss_pdf m_pi sig_pi a
  let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
  let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
  (rho_val = rho_mix_rational eps L_ratio) ∧ (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
  ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧ (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val)
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step09_compact_measure_pole_elimination` using `eq43_behavior_B_mixture_importance_ratio_and_tight_bound` and weighted `sumN Q` particle bound.",
            required_coq_theorem=f"{clow}_ngq_step09_compact_measure_pole_elimination",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch:
   Theorem eq43_behavior_B_mixture_importance_ratio_and_tight_bound (eps m_pi m_mu0 sig_pi sig_mu0 a : R) :
     0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
     let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val  := gauss_pdf m_pi sig_pi a in
     let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\\ (0 < rho_val /\\ rho_val <= 1 / (1 - eps)) /\\
     (1 / (1 - (1 / 4)) = 4 / 3) /\\ (mu_val * rho_val = pi_val /\\ mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val). *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step09_compact_measure_pole_elimination` using `eq43_behavior_B_mixture_importance_ratio_and_tight_bound` and weighted `sumN Q` expectation bound.",
        )
    else:
        ngq_step09 = StepContract(
            step_index=9,
            step_code="Step09",
            slot_key="SLOT_STEP_09",
            title=f"Step 9: Compact-Support Log-Importance Completion of Squares & Pole Elimination ({cid})",
            math_objective="Complete the square in \\ln\\rho(\\tau,\\xi) when \\sigma_\\mu > \\sigma_\\pi to prove uniform boundedness on compact support |\\tau| \\le B_\\tau over the empirical particle measure \\nu_n^{(Q)}.",
            structural_obligations=(
                r"The compact-support upper bound for \ln\rho requires \sigma_\mu > \sigma_\pi. "
                r"For all grid cells analyze the conditional action second moment separately: set h=2\sigma_\mu^2-\sigma_\pi^2. "
                r"For h>0 it equals \sigma_\mu^2\exp(\tau^2/h)/(\sigma_\pi\sqrt h), finite at any finite particle. "
                r"For h\le 0 it diverges. The Gaussian field variance pole does not apply to a finite empirical measure.",
            ),
            required_wls_assertions=("ngq_step09_general_log_rho_square", "ngq_step09_canonical_9_32_identity"),
            wls_assertion_specs={
                "ngq_step09_general_log_rho_square": "Verify general log-rho completion of squares `-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2 == -((sigmu^2 - sigpi^2)/(2*sigpi^2))*(xi + (sigmu/(sigmu^2 - sigpi^2))*tau)^2 + tau^2/(2*(sigmu^2 - sigpi^2))`.",
                "ngq_step09_canonical_9_32_identity": "Verify canonical `sigma_pi=4/5, sigma_mu=1` completion `(1/2)*xi^2 - (25/32)*(xi+tau)^2 == -(9/32)*(xi+(25/9)*tau)^2 + (25/18)*tau^2`.",
            },
            required_lean_theorem=f"{clow}_ngq_step09_compact_measure_pole_elimination",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def rho_compact_R (sig_pi sig_mu tau xi : ℝ) : ℝ
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_ngq_step09_compact_measure_pole_elimination` over `sumN Q` particle weights `wq` (`sumN Q wq = 1`) "
                "proving the `-9/32` log-importance completion of squares `(1/2)*xi^2 - (25/32)*(xi+tau)^2 = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2` "
                "and weighted particle upper bound `sumN Q (fun q => wq q * rho_q q) <= C_bound`."
            ),
            required_coq_theorem=f"{clow}_ngq_step09_compact_measure_pole_elimination",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Use `sumN`, `sumN_scale_r`, `sumN_nonneg_base`, `rho_compact_R` from V0001DMFT! *)""",
            coq_proof_goal_spec=(
                f"Prove `Theorem {clow}_ngq_step09_compact_measure_pole_elimination` over `sumN Q` particle weights `wq` (`sumN Q wq = 1`) "
                "proving the `-9/32` log-importance completion of squares and weighted `sumN Q` particle bound."
            ),
        )

    step11_extra: List[str] = [
        r"Q counts functional particles independently of the microscopic trajectory count R. "
        r"Use the Critic norm \sqrt{c_w^\top K_\phi c_w} and |F| only. At a zero quantile take the right-hand limit. "
        r"Weights enter expectations and Bessel covariance only. Advance each unmodified particle by the original batch law. "
        r"Recenter and reweight at n+1. Keep the change of weights and the Bessel factor in any difference formula.",
    ]
    if spec.sampling == "T":
        step11_extra.append(
            "SAMPLING `T` RESET OBLIGATION: Explicitly state the outer-step episodic start-distribution reset "
            "`p_{n,1} = p_0 = \\frac{1}{S}\\mathbf{1}` at `b = 1` of EVERY outer iteration `n`!"
        )
    if has_exact:
        step11_extra.append(
            f"EXACT OCCUPANCY OBLIGATION: Explicitly state `f_n^*(s) = d_{{\\pi_n,\\gamma}}(s)/{dyn_q_tag}(s)` and its policy-field sensitivity `\\partial f_n^*/\\partial m_{{\\pi,n}}`!"
        )

    return [
        ngq_step01,
        StepContract(
            step_index=2,
            step_code="Step02",
            slot_key="SLOT_STEP_02",
            title=f"Step 2: Multi-Constraint Dirac Delta Embedding with Emphatic Followon Trace ({cid})",
            math_objective=f"Embed active vector updates ({sec_str}) and scalar trajectory constraints (F_{{n,b+1}}, \\Delta_{{n,b}}, \\tau_{{n,b}}) via Dirac deltas, factoring F_{{n,b}}^w = {kc_s} G_{{n,b}}^w and F_{{n,b}}^\\pi = {ka_s} G_{{n,b}}^\\pi (with 1/\\sigma_\\pi^2).",
            structural_obligations=(f"Include `\\delta(F_{{n,b+1}} - {dyn_i_tag}(s'_{{n,b}}) - \\gamma\\rho_{{n,b}}F_{{n,b}})` and exact `(k_c, k_a)` force factorization with `1/\\sigma_\\pi^2`.",) + extra_oblig,
            required_wls_assertions=("ngq_step02_trace_force_factorization", "ngq_step02_kesten_recursion_step"),
            wls_assertion_specs={
                "ngq_step02_trace_force_factorization": "Verify trace-modulated critic/actor force factorization against unmodulated base forces `Gw = rho*Delta`, `Gpi = rho*Delta*Ract/sigpi^2`.",
                "ngq_step02_kesten_recursion_step": "Verify Kesten second-moment step `(inext + gamma*rho*Fcur)^2 - (inext^2 + 2*gamma*inext*rho*Fcur + gamma^2*rho^2*Fcur^2) == 0`.",
            },
            required_lean_theorem=f"{clow}_ngq_step02_dirac_and_kesten_step",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def dirac_eval {Y : Type*} (target : Y) (G : Y → ℝ) : ℝ := G target
theorem eq06_dirac_embedding_elimination {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
  dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
def force_pi (sig_pi rho Delta R_act : ℝ) : ℝ := rho * Delta * R_act / (sig_pi ^ 2)
theorem eq39_kesten_emphatic_trace_step_and_supercritical_l2 (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : ℝ) :
  let F_next := i_t + gamma * rho * F; let c_next_i := c_i + u_i + v_i * F; let c_next_j := c_j + u_j + v_j * F
  (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
  (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * F ^ 2) ∧
  (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * F ^ 2) ∧
  (let g_canon : ℝ := 199 / 200; let sp_canon : ℝ := 4 / 5; let h_canon : ℝ := 34 / 25; let base_l2 : ℝ := g_canon ^ 2 / (sp_canon * Real.sqrt h_canon)
   1 < base_l2 ∧ 1 < base_l2 * Real.exp (tau ^ 2 / h_canon))
""",
            lean_proof_goal_spec=(
                f"Prove `theorem {clow}_ngq_step02_dirac_and_kesten_step` in `namespace {cid}Cert` combining `dirac_eval` (`eq06_dirac_embedding_elimination`), "
                "`force_pi` (`1 / sig_pi ^ 2`), and the Kesten recursion polynomial identities `(eq39_kesten_emphatic_trace_step_and_supercritical_l2 ...).1` & `.2.1` & `.2.2.1`."
            ),
            required_coq_theorem=f"{clow}_ngq_step02_dirac_and_kesten_step",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq39_kesten_emphatic_trace_step_and_supercritical_l2 (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R) :
     let F_next := i_t + gamma * rho * F in let c_next_i := c_i + u_i + v_i * F in let c_next_j := c_j + u_j + v_j * F in
     (F_next^2 = i_t^2 + 2 * gamma * i_t * rho * F + (gamma^2) * (rho^2) * (F^2)) /\\
     (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * (F^2)) /\\
     (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * (F^2)) /\\
     (let g_canon := 199 / 200 in let sp_canon := 4 / 5 in let h_canon := 34 / 25 in let base_l2 := (g_canon^2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\\ 1 < base_l2 * exp ((tau^2) / h_canon)). *)
""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step02_dirac_and_kesten_step` combining `dirac_eval` and `eq39`.",
        ),
        StepContract(
            step_index=3,
            step_code="Step03",
            slot_key="SLOT_STEP_03",
            title=f"Step 3: Multi-Step Fourier Split with Explicit Trace Conjugate Field ({cid})",
            math_objective=f"Expand all Dirac constraints including \\hat{{F}}_{{n,b}}(F_{{n,b+1}} - {dyn_i_tag}(s'_{{n,b}}) - \\gamma\\rho_{{n,b}}F_{{n,b}}) into feature-independent kinematic action plus linear random-feature currents \\mathcal{{J}}_{{n,b}}.",
            structural_obligations=("Include `\\hat{F}_{n,b}` in `\\mathcal{S}_{\\mathrm{Fourier}}^{\\mathrm{NGQ}}` and linear currents `\\mathcal{J}_{n,b}^\\phi, \\mathcal{J}_{n,b}^{\\phi'}, \\mathcal{J}_{n,b}^\\psi`.",) + extra_oblig,
            required_wls_assertions=("ngq_step03_fourier_trace_split",),
            wls_assertion_specs={"ngq_step03_fourier_trace_split": "Verify exact polynomial split `StotLHS - (SkinNGQ + SfeatNGQ) == 0` including `Fhat*(Fnext - inext - gamma*rho*Ftr)` (+ `Xhateta` if learned, + `Xhaty` if G2/TC)."},
            required_lean_theorem=f"{clow}_ngq_step03_fourier_trace_split",
            lean_foundation_api_header=ngq03_lean_h,
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step03_fourier_trace_split` using `{ 'Param4` / `eq41_multi_iteration_fourier_4sec_split' if n_sec == 4 else 'eq07b_multi_iteration_fourier_split' }`.",
            required_coq_theorem=f"{clow}_ngq_step03_fourier_trace_split",
            coq_foundation_api_header=ngq03_coq_h,
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step03_fourier_trace_split` over `{ 'Param4' if n_sec == 4 else 'Param3' }`.",
        ),
        StepContract(
            step_index=4,
            step_code="Step04",
            slot_key="SLOT_STEP_04",
            title=f"Step 4: Conditional Disorder/Feature Gaussian Average Given Trace Path ({cid})",
            math_objective="At fixed trace path integrate the auxiliary Gaussian feature fields to derive the bilinear action.",
            structural_obligations=(_FEATURE_GRAM, r"Hold the trace path fixed in the currents for \mathcal{S}_{\mathrm{GA}}^{\mathrm{NGQ}}.") + extra_oblig,
            required_wls_assertions=("ngq_step04_trace_modulated_36terms",),
            wls_assertion_specs={"ngq_step04_trace_modulated_36terms": "Write `ScompactNG` and explicit bilinear expansion `SexplicitNG` (NOT `Expand[ScompactNG]`) and assert `Simplify[ScompactNG - SexplicitNG] == 0`."},
            required_lean_theorem=f"{clow}_ngq_step04_trace_36_term_expansion",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure KernelBlocks where (mat_pp mat_pp' mat_p'p' mat_ppsi mat_p'psi mat_ss : Mat)
def mat_mul_gram (_D K_dim : ℕ) (L_mat : Mat) : Mat := fun i j => sumN K_dim (fun k => L_mat i k * L_mat j k)
def quad_form (D : ℕ) (K_cov : Mat) (q : Vec) : ℝ := sumN D (fun i => sumN D (fun j => q i * K_cov i j * q j))
theorem eq08_gaussian_factor_quadratic_identity (D K_dim : ℕ) (L_mat : Mat) (q : Vec) :
  -(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) = -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
def S_GA_compact_LHS (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) : ℝ
def S_GA_expanded_RHS (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) : ℝ
theorem eq10_post_feature_average_36_term_expansion (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3)
  (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i) (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
""",
            lean_proof_goal_spec=f"Prove {clow}_ngq_step04_trace_36_term_expansion at fixed trace. " + _FEATURE_PROOF,
            required_coq_theorem=f"{clow}_ngq_step04_trace_36_term_expansion",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
   Theorem eq08_gaussian_factor_quadratic_identity : forall D K_dim L_mat q,
     - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q.
   Theorem eq10_post_feature_average_36_term_expansion (N M : nat) (KB : KernelBlocks)
     (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R) (w_R : Vec) (X Xhat : Param3) :
     (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
     (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
     S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat. *)""",
            coq_proof_goal_spec=f"Prove {clow}_ngq_step04_trace_36_term_expansion at fixed trace. " + _FEATURE_PROOF,
        ),
        StepContract(
            step_index=5,
            step_code="Step05",
            slot_key="SLOT_STEP_05",
            title=f"Step 5: Trace-Modulated Collective Order Parameters (H, U, Q) ({cid})",
            math_objective=f"Define all collective order parameters (H, U, Q) across active sectors ({sec_str}) absorbing quadratic multiplier/trace factors ({kc_s})^2, {kc_s}{ka_s}, ({ka_s})^2.",
            structural_obligations=(_FORCE_MOMENTS, "Include `H_`, `U_`, and quadratic multiplier-weighted `Q_{ww,n}, Q_{\\pi\\pi,n}, Q_{w\\pi,n}`.") + extra_oblig,
            required_wls_assertions=("ngq_step05_trace_Q_order_params",),
            wls_assertion_specs={
                "ngq_step05_trace_Q_order_params": (
                    "Verify quadratic `(kc^2, kc*ka, ka^2)` / trace factor grouping in `Qww, Qpp, Qwp`"
                    + (" AND explicitly include learned 4th-sector variables `feta`, `Feta`, `Qetaeta` (`Qetaeta = Feta^2`, `Qweta = Fw*Feta`, `Qpieta = Fpi*Feta`)!" if spec.has_learned_eta else ".")
                ),
            },
            required_lean_theorem=f"{clow}_ngq_step05_trace_Q_parameters",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """structure KernelBlocks where (mat_pp mat_pp' mat_p'p' mat_ppsi mat_p'psi mat_ss : Mat)
def blin (D1 D2 : ℕ) (A : Mat) (u v : Vec) : ℝ := sumN D1 (fun i => sumN D2 (fun j => u i * A i j * v j))
def S_GA_expanded_RHS (N M : ℕ) (KB : KernelBlocks) (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ) (w_R : Vec) (X Xhat : Param3) : ℝ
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
theorem eq38_learned_4sector_coupled_second_moment_expansion
  (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ) (hsp2 : sig_pi2 ≠ 0) :
  let eps_f := (i_sp - f_sp) + gamma * rho * f_s
  let h_w := eta_w * kc_v * rho * delta; let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act; let h_eta := eta_f * eps_f
  (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
  (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
  (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))
""",
            lean_proof_goal_spec=f"Prove {clow}_ngq_step05_trace_Q_parameters. " + _force_proof(spec),
            required_coq_theorem=f"{clow}_ngq_step05_trace_Q_parameters",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Prove over `sumN B` batch order parameters (NEVER a pure scalar `ring` identity without `sumN`!). *)""",
            coq_proof_goal_spec=f"Prove {clow}_ngq_step05_trace_Q_parameters. " + _force_proof(spec),
        ),
        _path_action_contract(spec),
        StepContract(
            step_index=7,
            step_code="Step07",
            slot_key="SLOT_STEP_07",
            title=f"Step 7: Causal MSRJD Stationarity & Kernel-Span Charge-Trace Subspace Projection ({cid})",
            math_objective=f"Prove \\mathcal{{S}}_{{\\mathrm{{pair}}}}^* = 0 and exact projection onto augmented charge-trace coordinates z_n = (c_{{a,n}} : a \\in \\{{{mov_str}\\}}; F_{{n,1}}).",
            structural_obligations=(
                r"Prove `\mathcal{S}_{\mathrm{pair}}^* = 0` and `V_{w,n} = K_\phi c_{w,n}, "
                + _policy_charge_projection(spec)
                + (r", f_{\eta,n}=1+K_\psi c_{\eta,n}" if spec.has_learned_eta else "")
                + "`.",
            ),
            required_wls_assertions=("ngq_step07_kernel_span_projection",),
            wls_assertion_specs={"ngq_step07_kernel_span_projection": "Verify 2x2 matrix kernel-span projection `VwLHS - Dot[Kphi, cwVec] == 0`."},
            required_lean_theorem=f"{clow}_ngq_step07_kernel_span_projection",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def gram_from_Phi (N : ℕ) (inv_N : ℝ) (Phi : Mat) : Mat := fun s t => inv_N * sumN N (fun j => Phi s j * Phi t j)
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step07_kernel_span_projection` using `gram_from_Phi` and `sumN_comm` (`inv_sN * sumN N (fun j => w_vec j * Phi s j) = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)`).",
            required_coq_theorem=f"{clow}_ngq_step07_kernel_span_projection",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution.
   Definition gram_from_Phi (N : nat) (inv_N : R) (Phi : Mat) : Mat.
   Prove exact high-dimensional `sumN N` -> `sumN S_cnt` kernel-span projection via `gram_from_Phi` and `sumN_comm`! *)""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step07_kernel_span_projection` using `gram_from_Phi` and `sumN_comm`.",
        ),
        StepContract(
            step_index=8,
            step_code="Step08",
            slot_key="SLOT_STEP_08",
            title=f"Step 8: Conditional HST & Non-Gaussian Single-Site Functional Measure Pushforward ({cid})",
            math_objective="Derive the Single-Site Functional Measure Pushforward \\nu_{n+1} = \\mathcal{T}_B^* \\nu_n. Show that partitioning the propagated particles by state preserves total mass and reproduces their first and second moments.",
            structural_obligations=("Include `\\nu_{n+1} = \\mathcal{T}_B^*\\nu_n` and `\\sum_{q=1}^Q w_{n,q} = 1`.",),
            required_wls_assertions=("ngq_step08_conditional_hst", "ngq_step08_functional_pushforward_mass"),
            wls_assertion_specs={
                "ngq_step08_conditional_hst": "Verify 2x2 conditional HST inverse quadratic form `(Transpose[uVec] . Inverse[Hmat] . uVec)[[1, 1]] == (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat]`.",
                "ngq_step08_functional_pushforward_mass": "Verify state-partitioned particle mass conservation.",
            },
            required_lean_theorem=f"{clow}_ngq_step08_functional_measure_pushforward",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq17_traj_2d_fourier_hst_completion_of_squares (Hdd Hdt Htt uD utau yD ytau : ℝ) (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
  let detH := Hdd * Htt - Hdt ^ 2; let aD := (Htt * uD - Hdt * utau) / detH; let atau := (-Hdt * uD + Hdd * utau) / detH
  (-(1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                 - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
     - (1 / 2) * (uD * aD + utau * atau) =
     -(1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) ∧
  (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau = yD * uD + ytau * utau) ∧
  (-(1 / 2) * (uD * aD + utau * atau) = -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
theorem eq46_functional_particle_pushforward_conservation (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
  (hw : sumN Q wq = 1) (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) = sumN Q (fun q => wq q * z_next q i) ∧
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) = sumN Q (fun q => wq q * (z_next q i * z_next q k))
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step08_functional_measure_pushforward` invoking `eq17_traj_2d_fourier_hst_completion_of_squares` and `eq46_functional_particle_pushforward_conservation`.",
            required_coq_theorem=f"{clow}_ngq_step08_functional_measure_pushforward",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* Import: From V0001DMFT Require Import Step07_08_Saddle_Causality_HST Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
   Theorem eq17_traj_2d_fourier_hst_completion_of_squares (Hdd Hdt Htt uD utau yD ytau : R) :
     let detH := Hdd * Htt - Hdt^2 in detH <> 0 ->
     let aD := (Htt * uD - Hdt * utau) / detH in let atau := (-Hdt * uD + Hdd * utau) / detH in
     (- (1 / 2) * ((Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2) - (Hdd * aD^2 + 2 * Hdt * aD * atau + Htt * atau^2)) - (1 / 2) * (uD * aD + utau * atau) =
      - (1 / 2) * (Hdd * yD^2 + 2 * Hdt * yD * ytau + Htt * ytau^2)) /\\
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau = yD * uD + ytau * utau) /\\
     (- (1 / 2) * (uD * aD + utau * atau) = - (1 / (2 * detH)) * (Htt * uD^2 - 2 * Hdt * uD * utau + Hdd * utau^2)).
   Theorem eq46_functional_particle_pushforward_conservation (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat) :
     sumN Q wq = 1 -> (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\\
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) = sumN Q (fun q => wq q * z_next q i) /\\
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) = sumN Q (fun q => wq q * (z_next q i * z_next q k)). *)""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step08_functional_measure_pushforward` combining `eq17` and `eq46`.",
        ),
        ngq_step09,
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
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """theorem eq47_ngq_frechet_mean_and_symmetric_covariance_evolution
  (Q : ℕ) (wq : Vec) (z dz : ℕ → Vec) (i k : ℕ) :
  let z_bar := fun r => sumN Q (fun q => wq q * z q r)
  let dz_bar := fun r => sumN Q (fun q => wq q * dz q r)
  let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s))
  let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s))
  let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s))
  let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s
  (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) ∧
  (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) * ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) ∧
  (M_next k i = M_next i k)
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step10_frechet_covariance_evolution` invoking `eq47_ngq_frechet_mean_and_symmetric_covariance_evolution`.",
            required_coq_theorem=f"{clow}_ngq_step10_frechet_covariance_evolution",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch:
   Theorem eq47_ngq_frechet_mean_and_symmetric_covariance_evolution (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat) :
     let z_bar := fun r => sumN Q (fun q => wq q * z q r) in let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
     let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
     let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
     let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
     let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
     (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\\
     (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) * ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\\
     (M_next k i = M_next i k). *)""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step10_frechet_covariance_evolution` invoking `eq47_ngq_frechet_mean_and_symmetric_covariance_evolution`.",
        ),
        StepContract(
            step_index=11,
            step_code="Step11",
            slot_key="SLOT_STEP_11",
            title=f"Step 11: Quenched Quantile Functional Operator & Closed Dual Core Evolution Equations ({cid})",
            math_objective=(
                "Unify the paper and solver finite-ensemble R quenched empirical quantile damping operator: "
                "quantile level q_* = \\max(0.95, 1 - \\frac{\\ln 2}{R}), quantile thresholds F_{*,n}^{(R)} = \\operatorname{Quantile}_{q_*}(|F_{n,q}|) "
                "and c_{*,n}^{(R)} = \\operatorname{Quantile}_{q_*}(\\|c_{w,n,q}\\|_{K_\\phi}), rational hinge damping weights "
                "\\tilde{\\omega}_{n,q}^{(R)} = [1 + (|F_{n,q}|/F_{*,n}^{(R)} - 1)_+^2 + (\\|c_{w,n,q}\\|_{K_\\phi}/c_{*,n}^{(R)} - 1)_+^2]^{-1}, "
                "normalized w_{n,q}^{(R)} = \\tilde{\\omega}_{n,q}^{(R)} / \\sum_{r=1}^Q \\tilde{\\omega}_{n,r}^{(R)}, and Bessel-corrected quenched covariance "
                "M_n^{(R)} = \\frac{1}{1 - \\sum_q (w_{n,q}^{(R)})^2}\\sum_{q=1}^Q w_{n,q}^{(R)}(z_{n,q}-\\bar{z}_n^{(R)})(z_{n,q}-\\bar{z}_n^{(R)})^\\top "
                + ("(with extreme-value Cramér horizon T_{\\max}(R) = \\ln R / I(v_2)), " if not is_beh_B else "(under bounded 4/3 mixture without Cramér blowup), ")
                + "and land explicitly on the two self-contained Dual Core Evolution Equations for \\bar{X}_{n+1}^{\\mathrm{macro}} and P_{n+1}^{\\mathrm{macro}}."
            ),
            structural_obligations=(
                "UNIFIED QUENCHED QUANTILE OPERATOR: Explicitly define `q_* = \\max(0.95, 1 - \\frac{\\ln 2}{R})`, quantile thresholds `(F_{*,n}^{(R)}, c_{*,n}^{(R)})`, rational hinge weights `\\tilde{\\omega}_{n,q}^{(R)}` / `w_{n,q}^{(R)}`, and Bessel-corrected `M_n^{(R)}`"
                + (" alongside `T_{\\max}(R) = \\frac{\\ln R}{I(v_2)}`." if not is_beh_B else "."),
                "EXPLICIT DUAL CORE EQUATION #1: Label `\\textbf{(I) Closed Macroscopic Dynamical Evolution Equation:}` and give `\\bar{X}_{n+1}^{\\mathrm{macro}}` (and `\\bar{m}_{n+1}^{\\mathrm{macro}}` / `\\bar{z}_{n+1}^{(R)}`) explicitly from step-`n` quenched functional particles.",
                r"Label \textbf{(II) Microscopic Noise Covariance Matrix Evolution Equation:} and give "
                r"P_{n+1}^{\mathrm{macro}} for the scaled fluctuations using M_{n+1}^{(R)} "
                r"from the propagated nodes with normalized weights and Bessel correction. State the "
                r"fluctuation variable sqrt(N)(c-mean(c)). Use V_c=[M]_{cc}=P/N for actual charge "
                r"covariance and project V_c in the rectangular Gram-Frobenius comparison. A separate Gaussian "
                r"Jacobian closure is inapplicable.",
            ) + tuple(step11_extra) + extra_oblig,
            required_wls_assertions=("ngq_step11_cramer_weight_norm", "ngq_step11_rect_gram_frobenius_isometry"),
            wls_assertion_specs={
                "ngq_step11_cramer_weight_norm": "Define rational hinge weights `om1 = 1/(1 + rF1^2 + rc1^2)`, `om2 = 1/(1 + rF2^2 + rc2^2)`, `Zom = om1 + om2`, `w1 = om1/Zom`, `w2 = om2/Zom`, and assert `Simplify[(w1 + w2) - 1] == 0`.",
                "ngq_step11_rect_gram_frobenius_isometry": "Verify rectangular Gram-Frobenius trace identity `P1 = Dot[Transpose[PhiM], M1, PsiM]; P2 = Dot[Transpose[PhiM], M2, PsiM]; AssertZero[..., Simplify[Tr[Dot[P1, Transpose[P2]]] - Tr[Dot[Dot[PhiM, Transpose[PhiM]], M1, Dot[PsiM, Transpose[PsiM]], Transpose[M2]]]]]`.",
            },
            required_lean_theorem=f"{clow}_ngq_step11_cramer_quenched_and_gram_isometry",
            lean_foundation_api_header=LEAN_FOUNDATIONS_COMMON_HEADER + """def pos_part_R (x : ℝ) : ℝ := max x 0
def quenched_quantile_raw_weight (F_q F_star cw_norm c_star : ℝ) : ℝ
def gram_from_Phi (N : ℕ) (inv_N : ℝ) (Phi : Mat) : Mat
def frob_inner (D : ℕ) (A B_m : Mat) : ℝ
def span_cov_rect_base (S_cnt _N : ℕ) (inv_N : ℝ) (Phi Psi M_s : Mat) : Mat
theorem eq48_quenched_quantile_damping_bessel_and_rect_gram
  (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : ℝ) (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q) :
  let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
  let Z_norm := sumN Q omega_raw; let w_R_q := fun q => omega_raw q / Z_norm
  let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1; let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2
  let K_L := gram_from_Phi N inv_N Phi; let K_R := gram_from_Phi N inv_N Psi
  (∀ q, 0 < omega_raw q ∧ omega_raw q ≤ 1) ∧ (0 < Z_norm ∧ sumN Q w_R_q = 1) ∧
  (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) ∧
  (frob_inner N P1 P2 = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))
""",
            lean_proof_goal_spec=f"Prove `theorem {clow}_ngq_step11_cramer_quenched_and_gram_isometry` invoking `eq48_quenched_quantile_damping_bessel_and_rect_gram`.",
            required_coq_theorem=f"{clow}_ngq_step11_cramer_quenched_and_gram_isometry",
            coq_foundation_api_header=COQ_FOUNDATIONS_COMMON_HEADER + """(* In V0001DMFT.Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch:
   Theorem eq48_quenched_quantile_damping_bessel_and_rect_gram (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : R)
     (Phi Psi M1 M2 : Mat) :
     (2 <= Q)%nat ->
     let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
     let Z_norm := sumN Q omega_raw in let w_R_q := fun q => omega_raw q / Z_norm in
     let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
     let K_L := gram_from_Phi N inv_N Phi in let K_R := gram_from_Phi N inv_N Psi in
     (forall q, 0 < omega_raw q /\\ omega_raw q <= 1) /\\ (0 < Z_norm /\\ sumN Q w_R_q = 1) /\\
     (0 < 1 - sumN Q (fun q => (w_R_q q)^2)) /\\
     (frob_inner N P1 P2 = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2))))). *)""",
            coq_proof_goal_spec=f"Prove `Theorem {clow}_ngq_step11_cramer_quenched_and_gram_isometry` invoking `eq48_quenched_quantile_damping_bessel_and_rect_gram`.",
        ),
    ]
