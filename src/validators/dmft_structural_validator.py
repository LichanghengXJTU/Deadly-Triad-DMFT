r"""
Formal Mathematical & Structural DMFT Equation Gatekeeper (`validators/dmft_structural_validator.py`).

Enforces rigorous ground-truth alignment with the reference CUDA/Python RL classification kernel (`catalog.py`, `model.cuh`, `train_kernels.cu`):
  1. Stage 1 Initial Microscopic RL Equation System (`M1..Mk`):
     - `M2` MUST carry `1/\sigma_\pi^2`;
     - `M1` & TD residual `\Delta_{n,b}` MUST carry `1/\sqrt{N}`; `M2` & policy means `m_\pi, m_\mu` MUST carry `1/\sqrt{M}`;
     - Behavior policy mean `m_{\mu,n}(s)` MUST explicitly carry baseline offset `b_\mu` (`= 0.3` canonical);
     - Policy gap `\tau_{n,b} = m_{\mu,n}(s_{n,b}) - m_{\pi,n}(s_{n,b})` sign MUST be unique and consistent across Stage 1 & Stage 2;
     - `learned` weight `f_{\eta,n}(s)` MUST carry `1 +` baseline offset; `unit` weight MUST simplify to `1`;
     - Behavior `B` MUST define `\varepsilon`-mixture `\mu_n = (1-\varepsilon)\pi_n + \varepsilon\mu_0` retaining `\sigma_\mu/\sigma_\pi`
       with tight upper bound `\rho \le 1/(1-\varepsilon) = 4/3` (banning `1/\varepsilon` and `4`).
  2. Stage 2 Step-by-Step DMFT Derivation Conclusions (`Step01..Step10/11`):
     - Bans Behavior `A` unbounded `\exp(\tau^2/h)` and false pole `v_s < h/2 = 0.68` / `h - 2C_{\tau\tau}` on Behavior `B`;
     - Enforces quadratic multiplier scaling `(k_c^2, k_c k_a, k_a^2)` in Step 5 `Q`-blocks;
     - Enforces dynamic `(P_{\mu_n}, q_{\mu_n})` on Behavior `B/T/D`, `p_0 = \frac{1}{S}\mathbf{1}` reset on `Sampling = T`,
       `f_n^*(s)` & Stein resolvent Jacobian `\partial f_n^*/\partial m_{\pi,n}` on `exact`, and unified empirical quantile
       quenched operator on NGQ `Step 11`;
     - Enforces explicit Dual Core Final Landing (`(I)` Closed Macroscopic Dynamical Evolution for `\bar{X}_{n+1}^{\mathrm{macro}}`
       and `(II)` Microscopic Noise Covariance Matrix Evolution for `P_{n+1}^{\mathrm{macro}}` with `A_n` and `\Sigma_{n,\mathrm{step}}^{\mathrm{macro}}`).
"""
from __future__ import annotations

import re
from typing import Dict, List, Tuple

from core.config_catalog import RLConfigSpec


def _has_any(text: str, patterns: List[str]) -> bool:
    return any(re.search(p, text) is not None for p in patterns)


def _check_d_coupling(m2: str, m3: str, all_tex: str) -> Tuple[bool, str]:
    """Check the simultaneous policy updates in the split-offset convention."""
    def compact(tex: str) -> str:
        tex = re.sub(r"\\(?:left|right|[bB]igg?[lr]?|cdot|[,;! ])|\s+|&", "", tex)
        tex = re.sub(r"([_^])\{(\\pi|\\mu|n|0)\}", r"\1\2", tex)
        tex = tex.replace("[", "(").replace("]", ")").replace("0.05", r"\lambda")
        return tex.replace(r"\lambda\eta_\pi", r"\eta_\pi\lambda")

    actor, tracker, fields = map(compact, (m2, m3, all_tex))
    for update in (actor, tracker):
        if re.search(r"\\(?:theta|beta)(?:\^\\(?:pi|mu))?_\{?n\+1", update.partition("=")[2]):
            return False, "D must read both pre-update parameters on each RHS, never a newly updated policy."

    def has_difference(update: str, rate: str, dest: str, source: str, prefix: str = "") -> bool:
        terms = (f"{prefix}+{rate}({source}-{dest})", f"{prefix}-{rate}({dest}-{source})")
        return sum(update.count(term) for term in terms) == 1

    pi, mu = r"\theta_n^\pi", r"\theta_n^\mu"
    pull, track = r"\eta_\pi\lambda", r"\eta_\mu"
    if rf"\theta_{{n+1}}^\pi={pi}" not in actor or not has_difference(actor, pull, pi, mu):
        return False, r"D M2 must add +\eta_\pi\lambda(\theta_n^\mu-\theta_n^\pi) once outside the sum."
    if r"\sum" in tracker or not has_difference(tracker, track, mu, pi, rf"\theta_{{n+1}}^\mu={mu}"):
        return False, r"D M3 must add +\eta_\mu(\theta_n^\pi-\theta_n^\mu) to the old behavior."
    for tag, other, rate, initial in ((r"\pi", r"\mu", pull, "0"), (r"\mu", r"\pi", track, r"b_\mu")):
        offset, source = rf"b_{{{tag},n}}", rf"b_{{{other},n}}"
        lhs = rf"b_{{{tag},n+1}}={offset}"
        if rf"b_{{{tag},0}}={initial}" not in fields or not has_difference(fields, rate, offset, source, lhs):
            return False, f"D must state {lhs}+{rate}({source}-{offset}) and b_{{{tag},0}}={initial}."
        if rf"m_{{{tag},n}}(s)={offset}+" not in fields:
            return False, rf"D policy field m_{{{tag},n}}(s) must start with its evolving offset {offset} + projection."
    return True, "OK"


def _quad_mult_patterns(mode: str, role_sym: str) -> List[str]:
    lpar = r"(?:\\left|\\bigl|\\Bigl)?"
    rpar = r"(?:\\right|\\bigr|\\Bigr)?"
    arg = r"(?:\s*\([^)]*\))?"
    prod_in_parens = r"(?:(?:\([^)]*\)|[^()=^])*)"
    base = [
        rf"{role_sym}{arg}\s*\^\{{\s*2\s*\}}",
        rf"{role_sym}{arg}\^2",
        rf"{lpar}\(\s*{role_sym}{prod_in_parens}{rpar}\)\s*\^\{{\s*2\s*\}}",
        rf"{lpar}\(\s*{role_sym}{prod_in_parens}{rpar}\)\^2",
    ]
    if mode == "fixed":
        base += [
            rf"k_\{{?0\}}?{arg}\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\(\s*k_\{{?0\}}?{prod_in_parens}{rpar}\)\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\(\s*1\s*\+\s*(?:0\.5|\\frac\{{1\}}\{{2\}})\s*x_[^)]*{rpar}\)\s*\^\{{?\s*2\s*\}}?",
        ]
    elif mode == "exact":
        base += [
            rf"f_?\{{?n?\}}?\^\{{?\*\}}?{arg}\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\(\s*f_?\{{?n?\}}?\^\{{?\*\}}?{prod_in_parens}{rpar}\)\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\(\s*\\frac\{{\s*d_\{{[^}}]*\}}{arg}\s*\}}\{{\s*q_\{{[^}}]*\}}{arg}\s*\}}\s*{rpar}\)\s*\^\{{?\s*2\s*\}}?",
        ]
    elif mode == "trace":
        base += [
            r"F_\{?n,\s*[b1]\}?\s*\^\{?\s*2\s*\}?",
            rf"{lpar}\(\s*F_\{{?n,\s*[b1]\}}?{prod_in_parens}{rpar}\)\s*\^\{{?\s*2\s*\}}?",
            r"F\^\{?\s*2\s*\}?",
        ]
    elif mode == "learned":
        base += [
            rf"f_\{{\\eta[^}}]*\}}{arg}\s*\^\{{?\s*2\s*\}}?",
            rf"f_\\eta{arg}\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\(\s*f_\{{\\eta[^}}]*\}}{prod_in_parens}{rpar}\)\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\(\s*f_\\eta{prod_in_parens}{rpar}\)\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\(\s*1\s*\+[^=^]*\\eta[^=^]*{rpar}\)\s*\^\{{?\s*2\s*\}}?",
            rf"{lpar}\[\s*1\s*\+[^=^]*\\eta[^=^]*{rpar}\]\s*\^\{{?\s*2\s*\}}?",
        ]
    return base


class DMFTStructuralValidator:
    """
    Deterministic structural, dimensional, and mathematical-form validator for DMFT derivations.
    """

    @staticmethod
    def _check_unique_tau_sign(ltx: str, context: str) -> Tuple[bool, str]:
        # Reject reversed tau = m_pi - m_mu or (theta^pi - theta^mu)^T psi
        reversed_pats = [
            r"\\tau(?:_\{[^}]*\}|_[A-Za-z0-9]+)?\s*(?:&\s*)?=\s*m_\{?\\pi",
            r"\\tau(?:_\{[^}]*\}|_[A-Za-z0-9]+)?\s*(?:&\s*)?=\s*\\frac\{[^}]*\\theta_\{?n\}?\^\{?\\pi\}?\s*-\s*\\theta_\{?n\}?\^\{?\\mu\}?",
            r"\\tau(?:_\{[^}]*\}|_[A-Za-z0-9]+)?\s*(?:&\s*)?=\s*\(\\theta_\{?n\}?\^\{?\\pi\}?\s*-\s*\\theta_\{?n\}?\^\{?\\mu\}?\)",
            r"R_\{?n,\s*b\}?\s*(?:&\s*)?=\s*m_\{?\\pi[^=]*-\s*a_\{?n,\s*b\}?",
        ]
        if _has_any(ltx, reversed_pats):
            return (
                False,
                f"[{context}] Sign convention violation: policy gap MUST be uniquely defined as "
                "`\\tau_{n,b} = m_{\\mu,n}(s_{n,b}) - m_{\\pi,n}(s_{n,b})` with `R_{n,b} = a_{n,b} - m_{\\pi,n}(s_{n,b})` "
                "(reversed `m_\\pi - m_\\mu` is forbidden)!",
            )
        return True, "OK"

    @staticmethod
    def _check_behavior_B_bans(ltx: str, context: str) -> Tuple[bool, str]:
        # 1. Ban Behavior-A unbounded second-moment factor exp(tau^2 / h) and false variance pole
        beh_a_leak_pats = [
            r"\\exp\s*(?:\\left|\\bigl|\\Bigl)?\(\s*\\frac\{\s*\\tau",
            r"\\exp\s*(?:\\left|\\bigl|\\Bigl)?\(\s*\\tau(?:\_\{[^}]*\})?\^\{?2\}?\s*/\s*h",
            r"e\^\{\s*\\tau(?:\_\{[^}]*\})?\^\{?2\}?\s*/\s*h",
            r"h\s*-\s*2\s*C_\{\\tau\\tau",
            r"h\s*-\s*2\s*v_s",
            r"v_\{\\mathrm\{crit\}\}\s*=\s*(?:\\frac\{h\}\{2\}|h/2|0\.68|\\frac\{17\}\{25\})",
            r"v_\{\\text\{crit\}\}\s*=\s*(?:\\frac\{h\}\{2\}|h/2|0\.68|\\frac\{17\}\{25\})",
            r"v_s\s*<\s*(?:\\frac\{h\}\{2\}|h/2|0\.68|\\frac\{17\}\{25\})",
        ]
        if _has_any(ltx, beh_a_leak_pats):
            return (
                False,
                f"[{context}] Behavior B mathematical error: unbounded Behavior-A second-moment `\\exp(\\tau^2/h)` "
                "or false Gaussian variance pole (`v_s < h/2 = 0.68`, `h - 2C_{\\tau\\tau}`) is STRICTLY FORBIDDEN "
                "under Behavior B (`\\mu_n = (1-\\varepsilon)\\pi_n + \\varepsilon\\mu_0` has `0 < \\rho \\le 1/(1-\\varepsilon) = 4/3` and `v_{\\mathrm{crit}} = +\\infty`)!",
            )
        # 2. Ban wrong upper bound 1/\varepsilon = 4
        wrong_bound_pats = [
            r"\\frac\{\s*1\s*\}\{\s*\\varepsilon\s*\}",
            r"(?<![-\+])1\s*/\s*\\varepsilon",
            r"\\varepsilon\^\{\s*-1\s*\}",
            r"\\rho(?:_\{[^}]*\})?\s*(?:\\le|\\leq|<)\s*4(?![\s/0-9.])",
            r"=\s*4(?:\.0+)?(?![\s/0-9.])\s*(?:\\text|\\mathrm|,|\.|\\\\|$)",
        ]
        if _has_any(ltx, wrong_bound_pats):
            return (
                False,
                f"[{context}] Behavior B upper-bound error: `1/\\varepsilon = 4` is mathematically FALSE for "
                "`\\mu_n = (1-\\varepsilon)\\pi_n + \\varepsilon\\mu_0`! The exact tight upper bound is "
                "`\\rho_{n,b} \\le \\frac{1}{1-\\varepsilon} = \\frac{4}{3}` (at `\\varepsilon = 0.25`).",
            )
        return True, "OK"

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

        # 1. Core parameter updates M1, M2, M3 & dimensional locks
        if not _has_any(m1, [r"w_\{?n\+1\}?"]):
            return False, "M1 must define the Critic batch update `w_{n+1} = w_n + ...`."
        if not _has_any(m1, [r"\\sqrt\{\s*N\s*\}", r"N\^\{-1/2\}"]):
            return False, "Dimensional scaling violation in M1: Critic update MUST include `1/\\sqrt{N}` feature scaling!"

        if not _has_any(m2, [r"\\theta_\{?n\+1\}?\^\{\\pi\}|\\theta_\{?n\+1\}?\^\\pi"]):
            return False, "M2 must define the Target Actor batch update `\\theta_{n+1}^\\pi = \\theta_n^\\pi + ...`."
        if not _has_any(m2, [r"\\sqrt\{\s*M\s*\}", r"M\^\{-1/2\}"]):
            return False, "Dimensional scaling violation in M2: Target Actor update MUST include `1/\\sqrt{M}` feature scaling!"
        if not _has_any(
            m2,
            [
                r"\\sigma_\{?\\pi\}?\^\{?\s*2\s*\}?",
                r"\\sigma_\{?\\pi\}?\^\{\s*-2\s*\}",
            ],
        ):
            return False, "Coefficient violation in M2: Target Actor Gaussian score update MUST explicitly include `1/\\sigma_\\pi^2`!"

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

        # 3. Behavior mechanism fidelity (A, B, T, D)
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
        if spec.behavior == "D":
            ok_d, message = _check_d_coupling(m2, m3, all_tex)
            if not ok_d:
                return False, message

        # 4. Multiplier fidelity (kc, ka), unit=1 simplification, and learned `1 +` offset
        for role_lbl, mode, target_eq in (("kc", spec.kc, m1), ("ka", spec.ka, m2)):
            eq_lbl = "M1" if role_lbl == "kc" else "M2"
            raw_sym_pat = r"k_\{?c\}?" if role_lbl == "kc" else r"k_\{?a\}?"
            if mode == "unit" and _has_any(target_eq, [raw_sym_pat]):
                return (
                    False,
                    f"{role_lbl}='unit' in {eq_lbl} MUST simplify to constant `1` (do NOT leave abstract `{role_lbl}` unexpanded)!",
                )
            if mode == "fixed" and not _has_any(target_eq, [r"k_\{?0\}?"]):
                return False, f"{role_lbl}='fixed' requires `k_0(s_{{n,b}})` in {eq_lbl}!"
            if mode == "exact" and not _has_any(target_eq, [r"f\^\{\*\}", r"f\^\*", r"f_\{?n\}?\^\{\*\}", r"f_\{?n\}?\^\*"]):
                return False, f"{role_lbl}='exact' requires analytical occupancy ratio `f_n^*(s_{{n,b}})` (or `f^*(s_{{n,b}})`) in {eq_lbl}!"
            if mode == "trace" and not _has_any(target_eq, [r"F_\{?n,\s*b\}?"]):
                return False, f"{role_lbl}='trace' requires followon trace `F_{{n,b}}` in {eq_lbl}!"
            if mode == "learned" and not _has_any(target_eq, [r"f_\{\\eta", r"f_\\eta"]):
                return False, f"{role_lbl}='learned' requires learned state multiplier `f_{{\\eta,n}}(s_{{n,b}})` in {eq_lbl}!"
            if mode in ("unit", "fixed", "exact") and _has_any(
                target_eq,
                [r"(?<![A-Za-z\\])i_?\{?n?\}?\s*\(", r"(?<![A-Za-z\\])i_?\{?n?\}?\\left\(", r"(?<![A-Za-z\\])i_\{n,\s*b\}"],
            ):
                return (
                    False,
                    f"{role_lbl}='{mode}' in {eq_lbl} must NOT multiply by state interest `i(s_{{n,b}})`! "
                    "In `train_kernels.cu`, `unit`=1, `fixed`=k_0(s), and `exact`=f_n^*(s)=d_{\\pi_n,\\gamma}(s)/q_{\\mu_n}(s) "
                    "are used directly without an extra `i(s)` factor.",
                )

        if spec.has_learned_eta:
            if not _has_any(all_tex, [r"\\eta_\{?n\+1\}?\s*(?:&\s*)?="]):
                return False, "Configuration with `learned` multiplier must include `\\eta_{n+1} = \\eta_n + ...` equation!"
            if not _has_any(all_tex, [r"\bi_?\{?n?\}?\s*\(", r"\bi_?\{?n?\}?\\left\(", r"\bi_\{n,\s*b\}"]):
                return False, "Learned multiplier update `\\eta_{n+1}` must include state interest `i(s'_{n,b})`!"
            # Enforce `1 +` baseline offset in f_{\eta,n}(s) = 1 + \eta_n^\top \psi(s) / \sqrt{M}
            if not _has_any(
                all_tex,
                [
                    r"f_\{\\eta[^=]*=\s*1\s*\+",
                    r"f_\\eta[^=]*=\s*1\s*\+",
                    r"1\s*\+\s*\\frac\{\s*\\eta_\{?n\}?\^\{?\\top\}?",
                    r"1\s*\+\s*\\frac\{\s*1\s*\}\{\s*\\sqrt\{\s*M\s*\}\s*\}\s*\\eta",
                    r"1\s*\+\s*\\eta_\{?n\}?\^\{?\\top\}?",
                ],
            ):
                return (
                    False,
                    "Baseline offset violation: `learned` state weight `f_{\\eta,n}(s)` MUST explicitly include the `1 +` offset "
                    "(`f_{\\eta,n}(s) = 1 + \\eta_n^\\top\\psi(s)/\\sqrt{M}`)!",
                )

        if spec.has_emphatic_trace:
            if not _has_any(all_tex, [r"F_\{n,\s*b\+1\}"]):
                return False, "Emphatic trace configuration must include followon recursion `F_{n,b+1} = i(s'_{n,b}) + \\gamma\\rho_{n,b}F_{n,b}`!"
        else:
            if _has_any(all_tex, [r"F_\{n,\s*b\+1\}"]):
                return False, "Non-trace configuration must NOT include followon trace recursion `F_{n,b+1}`!"

        # 5. Local fields (\Delta_{n,b} with 1/\sqrt{N}, \tau_{n,b} with 1/\sqrt{M} & b_\mu, unique sign)
        delta_eqs = [v for v in by_id.values() if re.search(r"\\Delta_\{?n,\s*b\}?", v) and "=" in v]
        tau_eqs = [v for v in by_id.values() if re.search(r"\\tau_\{?n,\s*b\}?", v) and "=" in v]
        rho_eqs = [v for v in by_id.values() if re.search(r"\\rho_\{?n,\s*b\}?\s*(?:&\s*)?=", v)]

        has_ratio_aux = (
            _has_any(all_tex, [r"R_\{n,\s*b\}|R\s*\("])
            if spec.behavior != "B"
            else _has_any(all_tex, [r"R_\{n,\s*b\}|R\s*\(|L_\{n,\s*b\}|P_\{\\mu_n\}|\\varepsilon"])
        )
        if not (delta_eqs and tau_eqs and has_ratio_aux and rho_eqs):
            return False, "Microscopic system must explicitly define equations for `\\Delta_{n,b}`, `\\tau_{n,b}`, `R_{n,b}` (or mixture law), and `\\rho_{n,b}`!"

        # Check 1/\sqrt{N} consistency in TD residual equation (not just in M1)
        delta_joined = "\n".join(delta_eqs)
        if not _has_any(delta_joined, [r"\\sqrt\{\s*N\s*\}", r"N\^\{-1/2\}"]) and not _has_any(
            all_tex, [r"V_\{?w[^=]*=\s*[^=]*\\sqrt\{\s*N\s*\}"]
        ):
            return (
                False,
                "Dimensional scaling violation in TD residual `\\Delta_{n,b}`: value projection `w_n^\\top\\phi(s)/\\sqrt{N}` MUST explicitly carry `1/\\sqrt{N}`!",
            )

        # Check 1/\sqrt{M} consistency & baseline offset b_\mu in policy mean / gap equation
        tau_joined = "\n".join(tau_eqs)
        if not _has_any(tau_joined, [r"\\sqrt\{\s*M\s*\}", r"M\^\{-1/2\}"]) and not _has_any(
            all_tex, [r"m_\{?\\pi[^=]*=\s*[^=]*\\sqrt\{\s*M\s*\}"]
        ):
            return (
                False,
                "Dimensional scaling violation in policy gap `\\tau_{n,b}`: policy mean projections `m_{\\pi,n}, m_{\\mu,n}` MUST explicitly carry `1/\\sqrt{M}`!",
            )

        if not _has_any(all_tex, [r"b_\{?\\mu\}?", r"\\Delta\s*m", r"0\.3(?![0-9])", r"\\frac\{3\}\{10\}"]):
            return (
                False,
                "Baseline offset violation: behavior policy mean field `m_{\\mu,n}(s) = b_\\mu + (\\theta_n^\\mu)^\\top\\psi(s)/\\sqrt{M}` "
                "MUST explicitly include baseline offset `b_\\mu` (`= 0.3` canonical)!",
            )

        ok_sign, msg_sign = self._check_unique_tau_sign(all_tex, f"{spec.config_id}_Stage1")
        if not ok_sign:
            return False, msg_sign

        # Require positive orientation \tau_{n,b} = m_\mu - m_\pi or b_\mu + (\theta^\mu - \theta^\pi)
        if not _has_any(
            tau_joined,
            [
                r"m_\{?\\mu[^=]*-\s*m_\{?\\pi",
                r"b_\{?\\mu\}?\s*\+[^=]*\\theta_\{?n\}?\^\{?\\mu\}?[^=]*-\s*[^=]*\\theta_\{?n\}?\^\{?\\pi\}?",
                r"\\theta_\{?n\}?\^\{?\\mu\}?\s*-\s*\\theta_\{?n\}?\^\{?\\pi\}?",
            ],
        ):
            return (
                False,
                "Policy gap `\\tau_{n,b}` must explicitly state `\\tau_{n,b} = m_{\\mu,n}(s_{n,b}) - m_{\\pi,n}(s_{n,b})`!",
            )

        # 6. Behavior B mixture ratio & tight 4/3 bound fidelity
        if spec.behavior == "B":
            ok_b, msg_b = self._check_behavior_B_bans(all_tex, f"{spec.config_id}_Stage1")
            if not ok_b:
                return False, msg_b
            rho_joined = "\n".join(rho_eqs)
            if "\\varepsilon" not in rho_joined or not _has_any(rho_joined, [r"1\s*-\s*\\varepsilon"]):
                return (
                    False,
                    "Behavior B importance ratio `\\rho_{n,b}` MUST explicitly write the `\\varepsilon`-mixture denominator with `(1 - \\varepsilon)` and `\\varepsilon`!",
                )
            if not _has_any(
                all_tex,
                [
                    r"\\frac\{\\sigma_\{?\\mu\}?\}\{\\sigma_\{?\\pi\}?\}",
                    r"\\sigma_\{?\\mu\}?\s*/\s*\\sigma_\{?\\pi\}?",
                    r"\\mathcal\{N\}\s*\([^)]*\\sigma_\{?\\pi\}?\^\{?2\}?",
                ],
            ):
                return (
                    False,
                    "Behavior B importance ratio `\\rho_{n,b}` MUST retain the variance prefactor `\\sigma_\\mu / \\sigma_\\pi` (or normalized Gaussian densities `\\mathcal{N}(\\cdot; m, \\sigma^2)`)!",
                )

        return True, f"Stage-1 Microscopic Structural & Dimensional Audit passed ({len(equations)} equations, active_sectors={list(spec.active_sectors)})."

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

        # Global sign convention & Behavior-B bans across ALL steps
        ok_sign, msg_sign = self._check_unique_tau_sign(ltx, f"{spec.config_id}_{step_code}")
        if not ok_sign:
            return False, msg_sign
        if spec.behavior == "B":
            ok_b, msg_b = self._check_behavior_B_bans(ltx, f"{spec.config_id}_{step_code}")
            if not ok_b:
                return False, msg_b

        is_gaussian = spec.dmft_route == "GAUSSIAN_10_STEP"

        # Step 1: Generating functional Z[J] / Z_4[J] / Z_5[J], zero-source normalization Z[0]=1, active sector sources
        if step_index == 1:
            if not _has_any(
                ltx,
                [
                    r"(?:Z|\\mathcal\{Z\})(?:_\{[^}]*\}|_[A-Za-z0-9]|\^\{[^}]*\}|\^[A-Za-z0-9])*\s*(?:\\(?:left|big|Big|bigg|Bigg)l?)?\s*[\[\(]",
                    r"\\mathcal\{Z\}",
                ],
            ):
                return False, f"[{step_code}] Step 1 must define the MSRJD Path Field Generating Functional `Z[J...]` (or `Z_4[J...]` / `Z_5[J...]`)!"
            if not _has_any(ltx, [r"=\s*1(?![0-9./])"]):
                return False, f"[{step_code}] Step 1 must state exact zero-source unit normalization `Z[0,...] = 1`!"
            if spec.has_learned_eta and "\\eta" not in ltx:
                return False, f"[{step_code}] Active 4-sector learned config ({spec.config_id}) MUST include the `\\eta` sector (`J^\\eta`, `\\eta_n`) in `Z[J]`!"
            if spec.has_aux_y and not _has_any(ltx, [r"\by_\{?n\}?", r"J_\{?n\}?\^\{\?y\}?", r"J\^\{\?y\}?"]):
                return False, f"[{step_code}] Active G2/TC config ({spec.config_id}) MUST include the auxiliary `y` sector (`J^y`, `y_n`) in `Z[J]`!"
            if spec.sampling in ("M", "T") and not _has_any(
                ltx,
                [r"P_\{?\\mu", r"P\(", r"P\\left\(", r"s_\{n,\s*b\+1\}", r"s'_\{n,\s*b\}", r"p_t", r"p_n", r"p_\{n"],
            ):
                return False, f"[{step_code}] Continuing/rollout Markov config (sampling={spec.sampling}) must state the Markov state transition law (`s_{{n,b+1}} = s'_{{n,b}}` or `P_{{\\mu_n}}`) in Step 1!"
            if spec.behavior == "B":
                if not _has_any(
                    ltx,
                    [
                        r"\\frac\{\s*1\s*\}\{\s*1\s*-\s*\\varepsilon\s*\}",
                        r"1\s*/\s*\(\s*1\s*-\s*\\varepsilon\s*\)",
                        r"\(\s*1\s*-\s*\\varepsilon\s*\)\^\{\s*-1\s*\}",
                        r"\\frac\{\s*4\s*\}\{\s*3\s*\}",
                        r"4/3",
                    ],
                ):
                    return (
                        False,
                        f"[{step_code}] Behavior B Step 1 MUST explicitly state the tight mixture importance-ratio bound `\\rho_{{n,b}} \\le \\frac{{1}}{{1-\\varepsilon}} = \\frac{{4}}{{3}}`!",
                    )
                if not _has_any(ltx, [r"P_\{\\mu_n\}", r"q_\{\\mu_n\}", r"\(1\s*-\s*\\varepsilon\)\s*P_\{\\pi"]):
                    return (
                        False,
                        f"[{step_code}] Behavior B Step 1 MUST explicitly state the dynamic per-step mixture Markov kernel `P_{{\\mu_n}} = (1-\\varepsilon)P_{{\\pi_n}} + \\varepsilon P_{{\\mu_0}}` / `q_{{\\mu_n}}`!",
                    )

        # Step 2: Dirac delta path-integral embedding & exact config forces
        elif step_index == 2:
            if "\\delta" not in ltx:
                return False, f"[{step_code}] Step 2 must embed microscopic updates and local fields via Dirac delta distributions `\\delta(...)`!"
            if ("exact" in (spec.kc, spec.ka)) and not _has_any(ltx, [r"f\^\{\*\}", r"f\^\*", r"f_\{?n\}?\^\{\*\}", r"f_\{?n\}?\^\*"]):
                return False, f"[{step_code}] Config {spec.config_id} has `exact` multiplier; Step 2 force definitions MUST explicitly include `f_n^*`!"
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

        # Step 5: Collective DMFT Order Parameters (H, U, Q) & Quadratic Multiplier Scaling
        elif step_index == 5:
            for req_pat, req_lbl in ((r"\bH_|\bH\^", "H"), (r"\bU_|\bU\^", "U"), (r"\bQ_|\bQ\^", "Q")):
                if not _has_any(ltx, [req_pat]):
                    return False, f"[{step_code}] Step 5 must define all three collective order-parameter families (`H`, `U`, `Q`), missing `{req_lbl}`!"
            if spec.has_learned_eta and "\\eta" not in ltx:
                return False, f"[{step_code}] Config {spec.config_id} has active `\\eta` sector; Step 5 order parameters `Q_{{ac,n}}` / `U_{{a,u,n}}` must span `\\eta`!"
            if spec.kc != "unit" and not _has_any(ltx, _quad_mult_patterns(spec.kc, r"k_\{?c(?:,\s*n(?:,\s*b)?)?\}?")):
                return (
                    False,
                    f"[{step_code}] Quadratic multiplier scaling violation: `kc='{spec.kc}'` MUST appear SQUARED (`k_c^2` / `({spec.kc})^2`) in Critic second-moment `Q_{{ww,n}}`!",
                )
            if spec.ka != "unit" and not _has_any(ltx, _quad_mult_patterns(spec.ka, r"k_\{?a(?:,\s*n(?:,\s*b)?)?\}?")):
                return (
                    False,
                    f"[{step_code}] Quadratic multiplier scaling violation: `ka='{spec.ka}'` MUST appear SQUARED (`k_a^2` / `({spec.ka})^2`) in Actor second-moment `Q_{{\\pi\\pi,n}}`!",
                )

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
            if spec.behavior == "D" and not all(
                re.search(rf"b_\{{\\{tag},\s*n\}}", ltx) for tag in ("pi", "mu")
            ):
                return False, r"Step 7 must include both D offsets b_{\pi,n}, b_{\mu,n} in the projected policy fields."

        # Step 8: Dual HST Langevin equation (Route A) or Single-Site Functional Measure Pushforward (Route B)
        elif step_index == 8:
            if is_gaussian:
                if "\\mathcal{N}" not in ltx or not _has_any(ltx, [r"\\zeta", r"D_\{?n\}?", r"\\mathrm\{HST\}", r"\\text\{HST\}"]):
                    return False, f"[{step_code}] Gaussian Step 8 must derive both `\\mathcal{{N}}(\\mu_n, C_n)` and HST parameter noise `\\zeta_n^{{\\mathrm{{HST}}}} \\sim \\mathcal{{N}}(0, D_n^{{\\mathrm{{HST}}}})`!"
            else:
                if "\\nu" not in ltx or "\\mathcal{T}" not in ltx:
                    return False, f"[{step_code}] NGQ Step 8 must derive the single-site functional measure pushforward `\\nu_{{n+1}} = \\mathcal{{T}}_B^* \\nu_n`!"

        # Step 9: Action-noise / mixture integration, Wick moments & pole analysis
        elif step_index == 9:
            if spec.behavior == "B":
                if not _has_any(
                    ltx,
                    [
                        r"\\frac\{\s*1\s*\}\{\s*1\s*-\s*\\varepsilon\s*\}",
                        r"1\s*/\s*\(\s*1\s*-\s*\\varepsilon\s*\)",
                        r"\(\s*1\s*-\s*\\varepsilon\s*\)\^\{[^}]*\}",
                        r"\\frac\{\s*4\s*\}\{\s*3\s*\}",
                        r"4/3",
                    ],
                ):
                    return (
                        False,
                        f"[{step_code}] Behavior B Step 9 MUST explicitly derive the tight bounded mixture second-moment ceiling `\\le \\frac{{1}}{{1-\\varepsilon}} = \\frac{{4}}{{3}}`!",
                    )
            else:
                if is_gaussian:
                    if not _has_any(
                        ltx,
                        [
                            r"2\s*\\sigma_\{?\\mu\}?\^\{?2\}?\s*-\s*\\sigma_\{?\\pi\}?\^\{?2\}?",
                            r"v_\{\\mathrm\{crit\}\}",
                            r"v_\{\\text\{crit\}\}",
                        ],
                    ):
                        return False, f"[{step_code}] Step 9 must explicitly derive the Gaussian importance second-moment threshold `h = 2\\sigma_\\mu^2 - \\sigma_\\pi^2` and `v_{{\\mathrm{{crit}}}} = h/2`!"
                    if not _has_any(ltx, [r"\\exp", r"\be\^"]):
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
                [r"\\rho", r"\\sigma_\{?\\pi\}?|\\varepsilon"],
                "Step 9 must integrate action exploration noise / mixture law under Step 8's local-field law",
            ),
            10: (
                [r"n\+1", r"\\top|\^T|\^\{\\mathsf\{T\}\}"],
                "Step 10 must close n -> n+1 Macroscopic Dynamical and Noise Covariance Matrix equations",
            ),
            11: (
                [r"n\+1", r"\\top|\^T|\^\{\\mathsf\{T\}\}"],
                "Step 11 must close the quenched quantile operator and explicit n -> n+1 Dual Core Evolution Equations",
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
        r"""
        Enforces strict formal mathematical & physical structure on the final derived
        Dual Core Equations:
          (I)  Closed Macroscopic Dynamical Evolution Equation (`\bar{X}_{n+1}^{\mathrm{macro}}`)
          (II) Microscopic Noise Covariance Matrix Evolution Equation (`P_{n+1}^{\mathrm{macro}}`)
        plus Sampling=T `p_0` reset, `exact` resolvent Jacobian `\partial f_n^*/\partial m_{\pi,n}`,
        dynamic Behavior B/T/D `(P_{\mu_n}, q_{\mu_n})`, and NGQ quantile operator unification.
        """
        ltx = conclusion_latex
        is_gaussian = spec.dmft_route == "GAUSSIAN_10_STEP"
        is_final_landing = (is_gaussian and step_index == 10) or ((not is_gaussian) and step_index == 11)

        if not is_gaussian and step_index == 10:
            if not _has_any(ltx, [r"\\bar\{z\}_\{?n\+1\}?", r"\\overline\{z\}_\{?n\+1\}?"]):
                return False, f"[{step_code}] NGQ Step 10 must derive Fréchet mean evolution `\\bar{{z}}_{{n+1}} = \\bar{{z}}_n + \\overline{{\\Delta z}}_n`!"
            if "M_{n+1}" not in ltx or "\\top" not in ltx:
                return False, f"[{step_code}] NGQ Step 10 must derive symmetric Fréchet covariance evolution `M_{{n+1}} = \\Sigma_{{zz,n}} + C_{{n,\\mathrm{{ng}}}} + C_{{n,\\mathrm{{ng}}}}^\\top + \\Sigma_{{\\Delta\\Delta,n}}`!"
            return True, f"[{step_code}] NGQ Step 10 Fréchet Mean & Covariance Invariants certified."

        if is_final_landing:
            # 1. Explicit Dual Core Equation #1: Closed Macroscopic Dynamical Evolution Equation
            if not _has_any(
                ltx,
                [
                    r"\\bar\{\s*(?:\\mathbf\{)?X\}?\}(?:\^\{[^}]*\})?_\{?n\+1\}?",
                    r"\\overline\{\s*(?:\\mathbf\{)?X\}?\}(?:\^\{[^}]*\})?_\{?n\+1\}?",
                    r"\\bar\{X\}_\{?n\+1\}?",
                    r"\\overline\{X\}_\{?n\+1\}?",
                ],
            ) or not _has_any(
                ltx,
                [
                    r"\\(?:bar|overline)\{\s*[mcz]\s*\}(?:\^\{[^}]*\})?_\{[^}]*n\+1[^}]*\}",
                    r"\\(?:bar|overline)\{\s*[mcz]\s*\}(?:\^\{[^}]*\})?_n\+1",
                    r"\\(?:bar|overline)\{\\mu\}(?:\^\{[^}]*\})?_\{[^}]*n\+1[^}]*\}",
                    r"\\mu(?:\^\{[^}]*\})?_\{[^}]*n\+1[^}]*\}",
                    r"m_\{\\pi,\s*n\+1\}\^\{\\mathrm\{macro\}\}",
                    r"c_\{[^}]*n\+1\}\^\{\\mathrm\{macro\}\}",
                ],
            ):
                return (
                    False,
                    f"[{step_code}] Final Dual Core Equation #1 missing: MUST explicitly state `(I) Closed Macroscopic Dynamical Evolution Equation` "
                    "for `\\bar{X}_{n+1}^{\\mathrm{macro}}` alongside `\\bar{m}_{n+1}^{\\mathrm{macro}}` / `\\bar{c}_{n+1}^{\\mathrm{macro}}` / `\\bar{z}_{n+1}^{(R)}`!",
                )

            # 2. Explicit Dual Core Equation #2: Microscopic Noise Covariance Matrix Evolution Equation
            if not _has_any(
                ltx,
                [
                    r"P_\{?n\+1\}?\^\{\\mathrm\{macro\}\}",
                    r"P_\{?n\+1\}?",
                ],
            ) or not _has_any(
                ltx,
                [
                    r"A_\{?n\}?",
                    r"A_\{\\mathrm\{dyn\},\s*n\}",
                ],
            ) or not _has_any(
                ltx,
                [
                    r"\\Sigma_\{n,\s*\\mathrm\{step\}\}",
                    r"\\Sigma_\{\\mathrm\{step\},\s*n\}",
                    r"Q_\{?n\}?\^\{\(1\)\}",
                ],
            ):
                return (
                    False,
                    f"[{step_code}] Final Dual Core Equation #2 missing: MUST explicitly state `(II) Microscopic Noise Covariance Matrix Evolution Equation` "
                    "`P_{n+1}^{\\mathrm{macro}} = (I + A_n) P_n^{\\mathrm{macro}} (I + A_n)^\\top + \\Sigma_{n,\\mathrm{step}}^{\\mathrm{macro}}` "
                    "with explicit `A_n` and `\\Sigma_{n,\\mathrm{step}}^{\\mathrm{macro}}`!",
                )

            # 3. Explicit visual labels for the Two Core Equations
            if not (
                _has_any(ltx, [r"\(I\)", r"Macroscopic\s+Dynamical"])
                and _has_any(ltx, [r"\(II\)", r"Noise\s+Covariance"])
            ):
                return (
                    False,
                    f"[{step_code}] Final step MUST clearly label the two self-contained core equations with `\\textbf{{(I) ...}}` "
                    "(Closed Macroscopic Dynamical Evolution) and `\\textbf{{(II) ...}}` (Microscopic Noise Covariance Matrix Evolution)!",
                )

            # 4. Formal Matrix Symmetry / Transpose Invariant
            if (ltx.count("\\top") + ltx.count("\\mathsf{T}")) < 1:
                return (
                    False,
                    f"[{step_code}] Formal Noise Matrix Symmetry Check failed: `P_{{n+1}}^{{\\mathrm{{macro}}}}` must explicitly write matrix transpose `^\\top`!",
                )

            # 5. Sampling = T outer-step initial state reset p_0 = \frac{1}{S}\mathbf{1}
            if spec.sampling == "T":
                if not _has_any(ltx, [r"p_\{?0\}?", r"\\frac\{1\}\{S\}", r"1/S"]):
                    return (
                        False,
                        f"[{step_code}] Config {spec.config_id} has `Sampling = T` (episodic rollout batch); final step MUST explicitly write "
                        "the outer-step initial distribution reset `p_{n,1} = p_0 = \\frac{1}{S}\\mathbf{1}`!",
                    )

            # 6. `exact` occupancy f_n^*(s) AND its Stein resolvent Jacobian \partial f_n^* / \partial m_{\pi,n}
            if "exact" in (spec.kc, spec.ka):
                if not _has_any(ltx, [r"f_?\{?n?\}?\^\{\*\}", r"f_?\{?n?\}?\^\*"]):
                    return (
                        False,
                        f"[{step_code}] Config {spec.config_id} uses `exact` occupancy weight; final step MUST explicitly include `f_n^*(s)`!",
                    )
                if not _has_any(
                    ltx,
                    [
                        r"\\partial\s*f_?\{?n?\}?\^\{?\*\}?",
                        r"\\frac\{\\partial\s*f_?\{?n?\}?\^\{?\*\}?\}",
                        r"\\nabla_\{?m_\{?\\pi",
                        r"\(I\s*-\s*\\gamma\s*P_\{\\pi",
                    ],
                ):
                    return (
                        False,
                        f"[{step_code}] Config {spec.config_id} uses `exact` occupancy weight; final step MUST explicitly include "
                        "the Stein resolvent Jacobian derivative `\\partial f_n^* / \\partial m_{\\pi,n}` (via `(I - \\gamma P_{\\pi_n})^{-1}`) in `A_n`!",
                    )

            # 7. Dynamic Behavior B/T/D kernel update & Stein Jacobian in final step
            if spec.behavior in ("B", "T", "D"):
                if not _has_any(ltx, [r"P_\{\\mu_n\}", r"q_\{\\mu_n\}"]):
                    return (
                        False,
                        f"[{step_code}] Config {spec.config_id} has dynamic Behavior `{spec.behavior}`; final step MUST explicitly include "
                        "dynamic per-step `P_{\\mu_n}` / `q_{\\mu_n}`!",
                    )
                if is_gaussian:
                    if not _has_any(
                        ltx,
                        [
                            r"\\partial\s*P_\{\\mu_n\}",
                            r"\\partial\s*q_\{\\mu_n\}",
                            r"\\nabla_\{?m_\{?\\(?:pi|mu)",
                            r"\(\s*1\s*-\s*\\varepsilon\s*\)\s*\\frac\{\\partial\s*P_\{\\pi_n\}",
                            r"\\frac\{3\}\{4\}\s*\\frac\{\\partial\s*P_\{\\pi_n\}",
                        ],
                    ):
                        return (
                            False,
                            f"[{step_code}] Config {spec.config_id} has dynamic Behavior `{spec.behavior}` on Gaussian Route; Step 10 MUST explicitly include "
                            "the Stein linear-response Jacobian derivatives of the dynamic behavior law (`\\partial P_{\\mu_n} / \\partial m_{\\pi,n}` and `\\partial q_{\\mu_n} / \\partial m_{\\pi,n}`) inside `A_n`!",
                        )

            # 8. Active Multi-Sector Completeness & High-Dimensional Gram-Frobenius Isometry
            if spec.has_learned_eta and not _has_any(ltx, [r"\\eta", r"3S", r"4S"]):
                return (
                    False,
                    f"[{step_code}] Config {spec.config_id} has active learned-multiplier sector `\\eta`; final step MUST include `\\eta` in the closed sector blocks!",
                )
            if spec.has_aux_y and not _has_any(ltx, [r"\by\b", r"V_\{yy", r"c_\{y", r"P_\{yy", r"A_\{yy"]):
                return (
                    False,
                    f"[{step_code}] Config {spec.config_id} has active G2/TC auxiliary sector `y`; final step MUST include `y` in the closed sector blocks!",
                )
            if not _has_any(ltx, [r"\\tr\b", r"\\mathrm\{[tT]r\}", r"\\operatorname\{[tT]r\}"]):
                return (
                    False,
                    f"[{step_code}] Final step MUST include the high-dimensional Gram-Frobenius trace isometry (`\\tr(K_a ... K_b ...^\\top)`)!",
                )

            # 9. Route-specific checks (Gaussian Step 10 vs NGQ Step 11)
            if is_gaussian:
                if not _has_any(ltx, [r"\\frac\{1\}\{B\}", r"B\^\{-1\}", r"1/B"]):
                    return (
                        False,
                        f"[{step_code}] Formal Batch-B Scaling Check failed: Gaussian Step 10 must include `\\frac{{1}}{{B}}` innovation scaling!",
                    )
                if not _has_any(
                    ltx,
                    [
                        r"p_\{1,\s*n\}",
                        r"p_\{0,\s*n\}",
                        r"p_\{?n\}?\^\{\(",
                        r"W_\{1,\s*n\}",
                        r"W_\{?n\}?\^\{\(",
                        r"W_\{?n\}?\(s\)",
                        r"W_\{[^}]*\}\(s\)",
                        r"W_\{\\sigma",
                        r"p_\{?n\}?\(s\)",
                        r"p_\{n,\s*b\}",
                    ],
                ):
                    return (
                        False,
                        f"[{step_code}] Formal Total-Covariance Check failed: Gaussian Step 10 must include two-phase / state-conditional covariance decomposition!",
                    )
                if spec.sampling in ("M", "T") and not _has_any(
                    ltx,
                    [
                        r"P_\{?\\mu",
                        r"p_\{?n\+1\}?",
                        r"p_\{n,\s*b",
                        r"W_\{[^}]*\}\(s\)",
                        r"W_\{?n\}?\(s\)",
                        r"W_\{\\sigma",
                        r"\\mu_\{[^}]*\}\(s\)",
                        r"\\mu_\{?n\}?\(s\)",
                    ],
                ):
                    return (
                        False,
                        f"[{step_code}] Config {spec.config_id} uses Markov/Rollout sampling (`{spec.sampling}`); Step 10 MUST include Markov state-bridge propagation!",
                    )
            else:
                # NGQ Step 11: Unified empirical quantile quenched operator + Bessel M_n^{(R)}
                if "M_" not in ltx or "(R)" not in ltx:
                    return (
                        False,
                        f"[{step_code}] NGQ Step 11 must explicitly include Bessel-corrected quenched covariance `M_n^{{(R)}}` / `M_{{n+1}}^{{(R)}}`!",
                    )
                if not _has_any(ltx, [r"0\.95", r"q_\{\*\}", r"q_\*", r"Quantile"]) or not _has_any(
                    ltx, [r"F_\{\*", r"c_\{\*", r"\\tilde\{\\omega\}", r"w_\{n,\s*q\}\^\{\(R\)\}"]
                ):
                    return (
                        False,
                        f"[{step_code}] NGQ Step 11 paper-code unification check failed: MUST explicitly write the empirical quantile "
                        "quenched damping operator (`q_* = \\max(0.95, 1 - \\ln 2 / R)`, thresholds `F_{*,n}^{(R)}, c_{*,n}^{(R)}`, "
                        "and rational hinge damping weights `\\tilde{\\omega}_{n,q}^{(R)}` / `w_{n,q}^{(R)}`) matching the solver!",
                    )
                if spec.behavior != "B" and "T_{\\max}" not in ltx:
                    return (
                        False,
                        f"[{step_code}] Behavior-{spec.behavior} NGQ Step 11 must also include the finite-ensemble Cramér horizon `T_{{\\max}}(R) = \\ln R / I(v_2)`!",
                    )

        return True, f"[{step_code}] Final Dual Core Macroscopic Dynamical & Noise Covariance Matrix Formal Invariants certified."
