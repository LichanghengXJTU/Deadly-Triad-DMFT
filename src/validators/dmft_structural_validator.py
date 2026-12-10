r"""
Formal Mathematical & Structural DMFT Equation Gatekeeper (`validators/dmft_structural_validator.py`).

Audits the mathematical form, physical conservation/symmetry properties, multi-sector
completeness, and step-to-step causal continuity of:
  1. Stage 1 Initial Microscopic RL Equation System (`M1..Mk`) for exact `(objective, solver,
     behavior, sampling, kc, ka)` operator fidelity.
  2. Stage 2 Step-by-Step DMFT Derivation Conclusions (`Step01..Step10/11`), preventing
     agents from skipping active parameter sectors (`eta` for `learned`, `y` for `G2/TC`),
     dropping dynamic multipliers (`f^*` for `exact`, `k_0` for `fixed`, `F_{n,b}` for `trace`),
     or evading Markov state-chain coupling (`P_\mu`, intra-batch Markov bridge) on `M`/`T` configs.
  3. Dedicated Formal Mathematical Invariant Audit of the Final Closed **Macroscopic Dynamical
     Evolution Equation** and **Macroscopic Noise Evolution Matrix Equation**:
       - Explicit time-stepping mean recursion (`n -> n+1`) AND matrix covariance recursion (`n -> n+1`).
       - Explicit matrix transpose/symmetry structure (`^\top` in symmetric outer-product / bilinear forms).
       - Batch-`B` `1/B` single-step innovation vs propagation / cross-lag scaling.
       - Active-sector dimensionality & block completeness (e.g. 4-sector `(w, \theta^\pi, \theta^\mu, \eta)`
         / `3S` movable charge space for `V0031`).
       - Two-phase / state-conditional total-covariance decomposition.
       - Multi-sector Gram-Frobenius trace isometry (`\tr(K_a V_{ab,n} K_b V_{ab,n}^\top)`).
"""
from __future__ import annotations

import re
from typing import Dict, List, Tuple

from core.config_catalog import RLConfigSpec


def _has_any(text: str, patterns: List[str]) -> bool:
    return any(re.search(p, text) is not None for p in patterns)


class DMFTStructuralValidator:
    """
    Deterministic structural & mathematical-form validator for DMFT derivations.
    Complements `SymbolRegistryValidator`, `WolframSymbolicValidator`, `LeanFormalValidator`,
    and `CoqFormalValidator` by ensuring the derived equations themselves have the right
    physical structure, active sectors, boundary limits, and causal step-to-step linkage.
    """

    def validate_micro_system(
        self, spec: RLConfigSpec, equations: List[Dict[str, str]]
    ) -> Tuple[bool, str]:
        if len(equations) != spec.expected_micro_eq_count:
            return (
                False,
                f"Microscopic equation count mismatch: got {len(equations)}, expected {spec.expected_micro_eq_count}.",
            )

        by_id = {e.get("eq_id", ""): str(e.get("latex", "")).strip() for e in equations}
        for idx in range(1, spec.expected_micro_eq_count + 1):
            eid = f"M{idx}"
            if eid not in by_id or "=" not in by_id[eid]:
                return False, f"Missing or non-equation `{eid}` (every microscopic equation must contain `=`)."

        m1 = by_id["M1"]
        m2 = by_id["M2"]
        m3 = by_id["M3"]
        all_tex = "\n".join(by_id.values())

        # 1. Core parameter updates M1, M2, M3
        if not _has_any(m1, [r"w_\{?n\+1\}?"]):
            return False, "M1 must define the Critic batch update `w_{n+1} = w_n + ...`."
        if not _has_any(m2, [r"\\theta_\{?n\+1\}?\^\{\\pi\}|\\theta_\{?n\+1\}?\^\\pi"]):
            return False, "M2 must define the Target Actor batch update `\\theta_{n+1}^\\pi = \\theta_n^\\pi + ...`."
        if not _has_any(m3, [r"\\theta_\{?n\+1\}?\^\{\\mu\}|\\theta_\{?n\+1\}?\^\\mu|\\beta_\{?n\+1\}?"]):
            return False, "M3 must define the Behavior parameter update `\\theta_{n+1}^\\mu`."

        # 2. Critic Solver fidelity (TD vs G2 vs TC)
        if spec.solver == "TD":
            if _has_any(all_tex, [r"\by_\{?n\+1\}?"]) or _has_any(m1, [r"\by_\{?n\}?\b"]):
                return False, "TD solver configuration must NOT include fast-timescale auxiliary vector `y_n`!"
            if "\\Delta" not in m1:
                return False, "TD solver M1 must include one-step TD error `\\Delta_{n,b}`!"
        elif spec.solver == "G2":
            if not _has_any(all_tex, [r"\by_\{?n\+1\}?"]) or "y_" not in m1 or "\\gamma" not in m1:
                return False, "G2 (GTD2) solver must include auxiliary `y_{n+1}` update and `(\\phi - \\gamma\\phi') y_n^\\top\\phi/\\sqrt{N}` in M1!"
        elif spec.solver == "TC":
            if not _has_any(all_tex, [r"\by_\{?n\+1\}?"]) or "y_" not in m1 or "\\Delta" not in m1 or "\\gamma" not in m1:
                return False, "TC (TDC) solver must include both `\\Delta_{n,b}\\phi` and `-\\gamma\\phi'(y_n^\\top\\phi/\\sqrt{N})` in M1 plus `y_{n+1}`!"

        # 3. Behavior mechanism fidelity (A, B, T, D) — accept both braced and unbraced superscripts/subscripts
        if spec.behavior in ("A", "B"):
            if not _has_any(
                m3,
                [
                    r"\\eta_\{?\\mu\}?\s*=\s*0",
                    r"=\s*\\theta_\{?n\}?\^\{\\mu\}",
                    r"=\s*\\theta_\{?n\}?\^\\mu",
                    r"\\frac\{0\}",
                    r"\+\s*0(?![0-9.])",
                ],
            ):
                return False, f"Behavior {spec.behavior} has frozen behavior vector (`\\theta_{{n+1}}^\\mu = \\theta_n^\\mu`, `\\eta_\\mu = 0`) in M3!"
        else:
            if not _has_any(m3, [r"\\eta_\{?\\mu\}?"]):
                return False, f"Behavior {spec.behavior} must include active behavior tracking rate `\\eta_\\mu` in M3!"
        if spec.behavior == "D" and "\\lambda" not in m2 and "0.05" not in m2:
            return False, "Behavior D must include coupled actor pull-back term (`\\lambda` or `0.05`) in M2!"

        # 4. Multiplier fidelity (kc, ka)
        for role_lbl, mode, target_eq in (("kc", spec.kc, m1), ("ka", spec.ka, m2)):
            eq_lbl = "M1" if role_lbl == "kc" else "M2"
            if mode == "fixed" and not _has_any(target_eq, [r"k_\{?0\}?"]):
                return False, f"{role_lbl}='fixed' requires `k_0(s_{{n,b}})` in {eq_lbl}!"
            if mode == "exact" and not _has_any(target_eq, [r"f\^\{\*\}", r"f\^\*", r"f_\{?n\}?\^\{\*\}", r"f_\{?n\}?\^\*"]):
                return False, f"{role_lbl}='exact' requires analytical occupancy ratio `f^*(s_{{n,b}})` (or `f_n^*(s_{{n,b}})`) in {eq_lbl}!"
            if mode == "trace" and not _has_any(target_eq, [r"F_\{?n,\s*b\}?"]):
                return False, f"{role_lbl}='trace' requires followon trace `F_{{n,b}}` in {eq_lbl}!"
            if mode == "learned" and not _has_any(target_eq, [r"f_\{\\eta", r"f_\\eta"]):
                return False, f"{role_lbl}='learned' requires learned state multiplier `f_{{\\eta,n}}(s_{{n,b}})` in {eq_lbl}!"
            if mode in ("unit", "fixed", "exact") and _has_any(target_eq, [r"(?<![A-Za-z\\])i\s*\(", r"(?<![A-Za-z\\])i\\left\(", r"(?<![A-Za-z\\])i_\{n,\s*b\}"]):
                return (
                    False,
                    f"{role_lbl}='{mode}' in {eq_lbl} must NOT multiply by state interest `i(s_{{n,b}})`! "
                    "In the Deadly-Triad benchmark (`train_kernels.cu`), `unit`=1, `fixed`=k_0(s), and `exact`=f_n^*(s)=d_{\\pi_n,\\gamma}(s)/q_\\mu(s) "
                    "are used directly without an extra `i(s)` factor (`i(s)` enters ONLY emphatic `trace` F_{n,b+1} and `learned` \\eta_{n+1}).",
                )

        if spec.has_learned_eta:
            if not _has_any(all_tex, [r"\\eta_\{?n\+1\}?\s*="]):
                return False, "Configuration with `learned` multiplier must include `\\eta_{n+1} = \\eta_n + ...` equation!"
            if not _has_any(all_tex, [r"\bi\s*\(", r"\bi\\left\(", r"\bi_\{n,\s*b\}"]):
                return False, "Learned multiplier update `\\eta_{n+1}` must include state interest `i(s'_{n,b})`!"

        if spec.has_emphatic_trace:
            if not _has_any(all_tex, [r"F_\{n,\s*b\+1\}"]):
                return False, "Emphatic trace configuration must include followon recursion `F_{n,b+1} = i(s'_{n,b}) + \\gamma\\rho_{n,b}F_{n,b}`!"
        else:
            if _has_any(all_tex, [r"F_\{n,\s*b\+1\}"]):
                return False, "Non-trace configuration must NOT include followon trace recursion `F_{n,b+1}`!"

        # 5. Local fields & importance ratio
        if not (
            _has_any(all_tex, [r"\\Delta_\{n,\s*b\}"])
            and _has_any(all_tex, [r"\\tau_\{n,\s*b\}"])
            and _has_any(all_tex, [r"R_\{n,\s*b\}|R\s*\("])
            and _has_any(all_tex, [r"\\rho_\{n,\s*b\}"])
        ):
            return False, "Microscopic system must explicitly define `\\Delta_{n,b}`, `\\tau_{n,b}`, `R_{n,b}`, and `\\rho_{n,b}`!"
        if spec.behavior == "B" and "\\varepsilon" not in all_tex:
            return False, "Behavior B importance ratio `\\rho_{n,b}` must include mixture exploration weight `\\varepsilon`!"

        return True, f"Stage-1 Microscopic Structural Audit passed ({len(equations)} equations, active_sectors={list(spec.active_sectors)})."

    def validate_math_step(
        self,
        *,
        spec: RLConfigSpec,
        step_index: int,
        step_code: str,
        conclusion_latex: str,
        prev_step_latex: str,
        derivation_notes: str = "",
    ) -> Tuple[bool, str]:
        ltx = conclusion_latex.strip()
        if len(ltx) < 110:
            return False, f"[{step_code}] `conclusion_latex` is suspiciously short ({len(ltx)} chars < 110); write out the complete derived equations without evasion."
        eq_count = ltx.count("=")
        if eq_count < 2:
            return False, f"[{step_code}] `conclusion_latex` must contain at least 2 explicit mathematical equalities (`=`), found {eq_count}."

        if derivation_notes is not None and len(derivation_notes.strip()) < 60:
            return (
                False,
                f"[{step_code}] `derivation_chain_summary` is missing or too brief (< 60 chars); explain how this step transforms the previous step's equations into the current conclusion.",
            )

        is_gaussian = spec.dmft_route == "GAUSSIAN_10_STEP"

        # Step 1: Generating functional Z[J], zero-source normalization Z[0]=1, active sector sources
        if step_index == 1:
            if not _has_any(ltx, [r"Z\s*(?:\\(?:left|big|Big|bigg|Bigg)l?)?\s*[\[\(]", r"\\mathcal\{Z\}"]):
                return False, f"[{step_code}] Step 1 must define the MSRJD Path Field Generating Functional `Z[J...]`!"
            if not _has_any(ltx, [r"=\s*1(?![0-9.])"]):
                return False, f"[{step_code}] Step 1 must state exact zero-source unit normalization `Z[0,...] = 1`!"
            if spec.has_learned_eta and "\\eta" not in ltx:
                return False, f"[{step_code}] Active 4-sector learned config ({spec.config_id}) MUST include the `\\eta` sector (`J^\\eta`, `\\eta_n`) in `Z[J]` — do not drop `\\eta`!"
            if spec.has_aux_y and not _has_any(ltx, [r"\by_\{?n\}?", r"J_\{?n\}?\^\{\?y\}?", r"J\^\{\?y\}?"]):
                return False, f"[{step_code}] Active G2/TC config ({spec.config_id}) MUST include the auxiliary `y` sector (`J^y`, `y_n`) in `Z[J]`!"
            if spec.sampling in ("M", "T") and not _has_any(
                ltx,
                [r"P_\{?\\mu\}?", r"P\(", r"P\\left\(", r"s_\{n,\s*b\+1\}", r"s'_\{n,\s*b\}", r"p_t", r"p_n"],
            ):
                return False, f"[{step_code}] Continuing/rollout Markov config (sampling={spec.sampling}) must state the Markov state transition law (`s_{{n,b+1}} = s'_{{n,b}}` or `P_\\mu`) in Step 1!"

        # Step 2: Dirac delta path-integral embedding & exact config forces
        elif step_index == 2:
            if "\\delta" not in ltx:
                return False, f"[{step_code}] Step 2 must embed microscopic updates and local fields via Dirac delta distributions `\\delta(...)`!"
            if ("exact" in (spec.kc, spec.ka)) and not _has_any(ltx, [r"f\^\{\*\}", r"f\^\*", r"f_\{?n\}?\^\{\*\}", r"f_\{?n\}?\^\*"]):
                return False, f"[{step_code}] Config {spec.config_id} has `exact` multiplier; Step 2 force definitions MUST explicitly include `f^*`!"
            if ("fixed" in (spec.kc, spec.ka)) and not _has_any(ltx, [r"k_\{?0\}?"]):
                return False, f"[{step_code}] Config {spec.config_id} has `fixed` multiplier; Step 2 force definitions MUST explicitly include `k_0`!"
            if spec.has_learned_eta and "\\eta" not in ltx:
                return False, f"[{step_code}] Config {spec.config_id} has `learned` multiplier; Step 2 MUST embed the `\\eta_{{n+1}}` constraint and `f_{{\\eta,n}}`!"
            if spec.has_aux_y and not _has_any(ltx, [r"y_\{?n\+1\}?", r"c_\{?y\}?", r"F_\{[^}]*\}\^\{?y\}?"]):
                return False, f"[{step_code}] Config {spec.config_id} has `G2/TC` solver; Step 2 MUST embed the `y_{{n+1}}` constraint!"

        # Step 3: Fourier conjugate representation & linear random-feature currents
        elif step_index == 3:
            if "\\hat{" not in ltx and "\\widehat{" not in ltx:
                return False, f"[{step_code}] Step 3 must introduce Fourier conjugate fields (`\\hat{{w}}_n`, `\\hat{{\\theta}}_n^\\pi`, `\\hat{{\\Delta}}_{{n,b}}`, `\\hat{{\\tau}}_{{n,b}}`, etc.)!"
            if not _has_any(ltx, [r"\\mathcal\{J\}", r"\bJ_\{n,\s*b\}"]):
                return False, f"[{step_code}] Step 3 must factorize linear random-feature currents `\\mathcal{{J}}_{{n,b}}^\\phi, \\mathcal{{J}}_{{n,b}}^\\psi`!"
            if spec.has_learned_eta and "\\eta" not in ltx:
                return False, f"[{step_code}] Config {spec.config_id} has `learned` multiplier; Step 3 Fourier currents MUST include `\\hat{{\\eta}}_n` / `c_\\eta`!"

        # Step 4: High-dimensional Gaussian disorder/feature average
        elif step_index == 4:
            if not _has_any(ltx, [r"\\mathrm\{GA\}", r"\\text\{GA\}", r"_\{GA\}"]):
                return False, f"[{step_code}] Step 4 must derive the post-feature-averaged bilinear action `\\mathcal{{S}}_{{\\mathrm{{GA}}}}`!"
            if "K" not in ltx:
                return False, f"[{step_code}] Step 4 must include the limiting feature Gram kernel `K^*(s,s')` / `K_{{\\phi\\phi}}, K_{{\\psi\\psi}}`!"

        # Step 5: Collective DMFT Order Parameters (H, U, Q)
        elif step_index == 5:
            for req_pat, req_lbl in ((r"\bH_|\bH\^", "H"), (r"\bU_|\bU\^", "U"), (r"\bQ_|\bQ\^", "Q")):
                if not _has_any(ltx, [req_pat]):
                    return False, f"[{step_code}] Step 5 must define all three collective order-parameter families (`H`, `U`, `Q`), missing `{req_lbl}`!"
            if spec.has_learned_eta and "\\eta" not in ltx:
                return False, f"[{step_code}] Config {spec.config_id} has active `\\eta` sector; Step 5 order parameters `Q_{{ac,n}}` / `U_{{a,u,n}}` must span the `\\eta` sector!"

        # Step 6: Conjugate Lagrange multipliers & 3-part macroscopic action split
        elif step_index == 6:
            for part_tok in ("pair", "AC", "traj"):
                if part_tok not in ltx:
                    return False, f"[{step_code}] Step 6 must establish the three-part macroscopic action split (`\\mathcal{{S}}_{{\\mathrm{{pair}}}}`, `\\mathcal{{S}}_{{\\mathrm{{AC}}}}`, `\\mathcal{{S}}_{{\\mathrm{{traj}}}}`), missing `{part_tok}`!"
            if "\\Lambda" not in ltx:
                return False, f"[{step_code}] Step 6 must include conjugate Lagrange multipliers `\\Lambda`!"

        # Step 7: Causal MSRJD stationarity & vanishing of non-causal response terms
        elif step_index == 7:
            if "0" not in ltx or ("pair" not in ltx and "\\Lambda" not in ltx):
                return False, f"[{step_code}] Step 7 must prove causal MSRJD vanishing (`\\mathcal{{S}}_{{\\mathrm{{pair}}}}^* = 0` / `\\Lambda_H^* = \\Lambda_Q^* = 0`)!"

        # Step 8: Dual HST Langevin equation (Route A) or Single-Site Functional Measure Pushforward (Route B)
        elif step_index == 8:
            if is_gaussian:
                if "\\mathcal{N}" not in ltx or not _has_any(ltx, [r"\\zeta", r"D_\{?n\}?", r"\\mathrm\{HST\}", r"\\text\{HST\}"]):
                    return False, f"[{step_code}] Gaussian Step 8 must derive both the Gaussian local-field law `\\mathcal{{N}}(\\mu_n, C_n)` and HST parameter noise `\\zeta_n^{{\\mathrm{{HST}}}} \\sim \\mathcal{{N}}(0, D_n^{{\\mathrm{{HST}}}})`!"
            else:
                if "\\nu" not in ltx or "\\mathcal{T}" not in ltx:
                    return False, f"[{step_code}] NGQ Step 8 must derive the single-site functional measure pushforward `\\nu_{{n+1}} = \\mathcal{{T}}_B^* \\nu_n`!"

        # Step 9: Action-noise completion of squares, Wick moments & second-moment pole condition
        elif step_index == 9:
            if is_gaussian:
                if spec.behavior != "B":
                    if not _has_any(
                        ltx,
                        [
                            r"2\s*\\sigma_\{?\\mu\}?\^\{?2\}?\s*-\s*\\sigma_\{?\\pi\}?\^\{?2\}?",
                            r"v_\{\\mathrm\{crit\}\}",
                            r"v_\{\\text\{crit\}\}",
                        ],
                    ):
                        return False, f"[{step_code}] Step 9 must explicitly derive the Gaussian importance second-moment threshold `h = 2\\sigma_\\mu^2 - \\sigma_\\pi^2` and `v_{{\\mathrm{{crit}}}} = h/2`!"
                if not _has_any(ltx, [r"\\exp", r"\\varepsilon", r"\be\^"]):
                    return False, f"[{step_code}] Step 9 must derive conditional action-noise importance moments (`\\exp(\\tau^2/h)`)!"
            else:
                if "\\ln" not in ltx and "\\rho(" not in ltx and "\\rho\\left(" not in ltx:
                    return False, f"[{step_code}] NGQ Step 9 must complete the square in `\\ln\\rho(\\tau,\\xi)` on compact support `|\\tau| \\le B_\\tau`!"

        # Final Step(s): Closed Macroscopic Dynamical & Noise Matrix Evolution Equations
        if (is_gaussian and step_index == 10) or ((not is_gaussian) and step_index in (10, 11)):
            ok_fin, msg_fin = self.validate_final_macro_equations(
                spec=spec, step_index=step_index, step_code=step_code, conclusion_latex=ltx
            )
            if not ok_fin:
                return False, msg_fin

        # Verify causal continuity with previous step (when step_index >= 2)
        if step_index >= 2 and prev_step_latex:
            ok_chain, msg_chain = self._check_step_continuity(step_index, step_code, prev_step_latex, ltx, is_gaussian)
            if not ok_chain:
                return False, msg_chain

        return True, f"[{step_code}] DMFT Structural & Multi-Sector Continuity Audit passed."

    def _check_step_continuity(
        self, step_index: int, step_code: str, prev_ltx: str, cur_ltx: str, is_gaussian: bool
    ) -> Tuple[bool, str]:
        required_handoffs: Dict[int, Tuple[List[str], str]] = {
            2: (
                [r"Z\[|Z\\left\[|\\mathcal\{D\}|\\delta", r"\\rho"],
                "Step 2 must transform Step 1's Z[J] / importance ratio into constrained Dirac-delta path integrals",
            ),
            3: (
                [r"\\mathcal\{S\}|\bS_\{", r"\\mathcal\{J\}|\bJ_\{"],
                "Step 3 must Fourier-expand Step 2's Dirac delta constraints into S_kin + random-feature currents J",
            ),
            4: (
                [r"\\mathcal\{J\}|\bJ_\{|F_\{|G_\{"],
                "Step 4 must integrate random features over Step 3's currents J",
            ),
            5: (
                [r"\bH_|\bH\^", r"\bQ_|\bQ\^"],
                "Step 5 must group Step 4's bilinear action S_GA into collective order parameters (H, U, Q)",
            ),
            6: (
                [r"\\mathcal\{O\}|\bH_|\bQ_", r"\\Lambda"],
                "Step 6 must pair Step 5's order parameters with conjugate multipliers Lambda",
            ),
            7: (
                [r"\\Lambda", r"0"],
                "Step 7 must take saddle-point variations of Step 6's S_macro with respect to (O, Lambda)",
            ),
            8: (
                [r"\\mathcal\{N\}|\\nu"],
                "Step 8 must apply HST / measure pushforward to Step 7's causal saddle action",
            ),
            9: (
                [r"\\rho", r"\\sigma_\{?\\pi\}?"],
                "Step 9 must integrate action exploration noise under Step 8's local-field law",
            ),
            10: (
                [r"n\+1", r"\\top|\^T|\^\{\\mathsf\{T\}\}"],
                "Step 10 must close both n -> n+1 Macroscopic Dynamical and Noise Covariance Matrix equations",
            ),
        }
        if step_index in required_handoffs:
            pats, explanation = required_handoffs[step_index]
            for p in pats:
                if re.search(p, cur_ltx) is None:
                    return False, f"[{step_code}] Causal Step-Continuity Failure ({explanation}): missing pattern `{p}`."
        return True, "OK"

    def validate_final_macro_equations(
        self,
        *,
        spec: RLConfigSpec,
        step_index: int,
        step_code: str,
        conclusion_latex: str,
    ) -> Tuple[bool, str]:
        """
        Enforces strict formal mathematical & physical structure on the final derived
        Macroscopic Dynamical Evolution Equation and Macroscopic Noise Evolution Matrix Equation.
        """
        ltx = conclusion_latex
        is_gaussian = spec.dmft_route == "GAUSSIAN_10_STEP"

        if is_gaussian and step_index == 10:
            # 1. Explicit Macroscopic Dynamical Evolution Equation (n -> n+1 mean update)
            if not _has_any(
                ltx,
                [
                    r"\\bar\{c\}_\{?n\+1\}?",
                    r"\\overline\{c\}_\{?n\+1\}?",
                    r"\\bar\{X\}_\{?n\+1\}?",
                    r"\\mu_\{[^}]*n\+1\}",
                    r"\\mu_\{?n\+1\}?",
                    r"m_\{[^}]*n\+1\}",
                ],
            ):
                return (
                    False,
                    f"[{step_code}] Final Gaussian DMFT conclusion MUST contain the explicit closed Macroscopic Dynamical Evolution Equation (`\\bar{{c}}_{{n+1}} = \\bar{{c}}_n + \\bar{{b}}_n` or `\\mu_{{n+1}}(s)`).",
                )

            # 2. Explicit Macroscopic Noise Evolution Matrix Equation (n -> n+1 matrix recursion)
            if not _has_any(
                ltx,
                [
                    r"V_\{[^}]*n\+1\}",
                    r"V_\{?n\+1\}?",
                    r"P_\{[^}]*n\+1\}",
                    r"P_\{?n\+1\}?",
                    r"W_\{[^}]*n\+1\}",
                    r"W_\{?n\+1\}?",
                    r"\\Sigma_\{[^}]*n\+1\}",
                ],
            ):
                return (
                    False,
                    f"[{step_code}] Final Gaussian DMFT conclusion MUST contain the explicit closed Macroscopic Noise Evolution Matrix Equation (`V_{{c,n+1}} = ...` and/or `P_{{n+1}} = ...`).",
                )

            # 3. Formal Matrix Symmetry / Transpose Invariant
            transpose_cnt = ltx.count("\\top") + ltx.count("\\mathsf{T}")
            if transpose_cnt < 1:
                return (
                    False,
                    f"[{step_code}] Formal Noise Matrix Symmetry Check failed: `V_{{c,n+1}}` / `P_{{n+1}}` must explicitly write symmetric matrix transpose terms (`^\\top`, e.g., `(I+A_n)V_{{c,n}}(I+A_n)^\\top`, `P_n A_n^\\top + A_n P_n^\\top`).",
                )

            # 4. Batch-B Scaling Invariant (`1/B` innovation scaling)
            if not _has_any(ltx, [r"\\frac\{1\}\{B\}", r"B\^\{-1\}", r"1/B"]):
                return (
                    False,
                    f"[{step_code}] Formal Batch-B Scaling Check failed: Macroscopic Noise Matrix equation must include explicit `\\frac{{1}}{{B}}` single-step covariance innovation scaling!",
                )

            # 5. Two-Phase / State-Conditional Law of Total Covariance
            if not _has_any(
                ltx,
                [
                    r"p_\{1,\s*n\}",
                    r"p_\{0,\s*n\}",
                    r"W_\{1,\s*n\}",
                    r"W_\{?n\}?\(s\)",
                    r"W_\{[^}]*\}\(s\)",
                    r"W_\{\\sigma",
                    r"p_\{?n\}?\(s\)",
                    r"\\Sigma_\{[^}]*within",
                ],
            ):
                return (
                    False,
                    f"[{step_code}] Formal Total-Covariance Check failed: Step 10 must explicitly include the two-phase / state-conditional covariance decomposition (`V_{{c,n}}` in terms of `p_{{0,n}}, p_{{1,n}}, W_{{1,n}}` or per-state `(p_n(s), \\mu_n(s), W_n(s))`)!",
                )

            # 6. Continuing / Rollout Markov State-Bridge Obligation when sampling in ("M", "T")
            if spec.sampling in ("M", "T"):
                if not _has_any(
                    ltx,
                    [
                        r"P_\{?\\mu\}?",
                        r"p_\{?n\+1\}?",
                        r"W_\{[^}]*\}\(s\)",
                        r"W_\{?n\}?\(s\)",
                        r"W_\{\\sigma",
                        r"\\mu_\{[^}]*\}\(s\)",
                        r"\\mu_\{?n\}?\(s\)",
                        r"\\bar\{c\}_\{?n\}?\(s\)",
                    ],
                ):
                    return (
                        False,
                        f"[{step_code}] Config {spec.config_id} uses Markov/Rollout sampling (`{spec.sampling}`); Step 10 MUST include the Markov state-marginal / forward-backward bridge propagation (`P_\\mu^B` / per-state conditional moments) rather than pure i.i.d.-only formulas!",
                    )

            # 7. Active Multi-Sector Completeness in Final Macroscopic Equations
            if spec.has_learned_eta and not _has_any(ltx, [r"\\eta", r"3S"]):
                return (
                    False,
                    f"[{step_code}] Config {spec.config_id} has active learned-multiplier sector `\\eta`; Step 10 MUST specify the active sector set including `\\eta` (e.g. `a,b \\in \\{{w,\\pi,\\eta\\}}` or `\\{{w,\\pi,\\mu,\\eta\\}}`) in the macroscopic charge/covariance & Gram-Frobenius equations!",
                )
            if spec.has_aux_y and not _has_any(ltx, [r"\by\b", r"V_\{yy", r"c_\{y"]):
                return (
                    False,
                    f"[{step_code}] Config {spec.config_id} has active G2/TC auxiliary sector `y`; Step 10 MUST include `y` in the macroscopic charge/covariance equations!",
                )

            # 8. High-Dimensional Gram-Frobenius Isometry (`\tr(K_a V_{ab,n} K_b V_{ab,n}^\top)`)
            if not _has_any(ltx, [r"\\tr\b", r"\\mathrm\{[tT]r\}", r"\\operatorname\{[tT]r\}"]) or (
                "_F" not in ltx and "V_{" not in ltx
            ):
                return (
                    False,
                    f"[{step_code}] Step 10 must include the exact high-dimensional Gram-Frobenius trace isometry (`\\|P_{{ab,n}}\\|_F^2 = \\tr(K_a V_{{ab,n}} K_b V_{{ab,n}}^\\top)`)!",
                )

        elif (not is_gaussian) and step_index == 10:
            if not _has_any(ltx, [r"\\bar\{z\}_\{?n\+1\}?", r"\\overline\{z\}_\{?n\+1\}?"]):
                return False, f"[{step_code}] NGQ Step 10 must derive Fréchet mean evolution `\\bar{{z}}_{{n+1}} = \\bar{{z}}_n + \\overline{{\\Delta z}}_n`!"
            if "M_{n+1}" not in ltx or "\\top" not in ltx:
                return False, f"[{step_code}] NGQ Step 10 must derive symmetric Fréchet covariance evolution `M_{{n+1}} = \\Sigma_{{zz,n}} + C_{{n,\\mathrm{{ng}}}} + C_{{n,\\mathrm{{ng}}}}^\\top + \\Sigma_{{\\Delta\\Delta,n}}`!"

        elif (not is_gaussian) and step_index == 11:
            if "T_{\\max}" not in ltx or "M_n^{(R)}" not in ltx or not _has_any(ltx, [r"\\tr\b", r"\\mathrm\{[tT]r\}"]):
                return False, f"[{step_code}] NGQ Step 11 must include `T_{{\\max}}(R)`, Bessel-corrected quenched noise matrix `M_n^{{(R)}}`, and Gram-Frobenius trace isometry `\\tr(...)`!"

        return True, f"[{step_code}] Final Macroscopic Dynamical & Noise Matrix Formal Invariants certified."
