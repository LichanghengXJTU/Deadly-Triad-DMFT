"""Concrete Fourier and path-action contradictions in normalized MSRJD formulas.

Input uses operator_alignment._compact's notation. Match only explicit algebra,
leaving implicit measures, contour choices and general identities to review.
"""

from __future__ import annotations

import re

from core.config_catalog import RLConfigSpec


def _field_errors(spec: RLConfigSpec, t: str) -> list[str]:
    errors = []
    if spec.sampling == "M" and spec.has_emphatic_trace:
        # F_{0,1} is fixed and the M endpoints carry. Each new trace slot
        # appears on the left of exactly one chronological constraint.
        if (r"F_{0,1}=i_0(s_{0,1})" in t and r"F_{n+1,1}=F_{n,B+1}" in t
                and r"\delta(F_{n,b+1}-" in t
                and r"\prod_{n=0}^{L-1}\prod_{b=1}^BdF_{n,b}d\Delta_" in t
                and not re.search(r"dF_\{(?:n,b\+1|L,1|L-1,B\+1)\}", t)):
            errors.append("TRACE_MEASURE: integrate each new F_{n,b+1} once. The initial value is fixed and the final successor is needed.")
    if spec.sampling == "T" and spec.has_emphatic_trace:
        # A single response for the initial slot cannot be repeated B times.
        for term in re.findall(r"\\sum_\{b=1\}\^B\((K_\{n,b\}\^\{\(\d+\)\})\+"
                               r"(K_\{n,b\}\^\{\(\d+\)\})\)", t):
            if any(re.search(re.escape(k) + r"=[^;=]*\+\\hatF_n\^\{init\}"
                             r"\(F_\{n,1\}-i_n\(s_\{n,1\}\)\)", t) for k in term):
                errors.append("TRACE_RESET: include the initial trace response once per T block. Move it outside the sample sum or multiply it by the first-slot indicator.")
                break
    if spec.has_learned_eta and spec.sampling in ("M", "T"):
        # One f constraint per path node. A per-sample pair of independent
        # f and f' copies is also valid and does not match this pattern.
        for prefix in ("", r"\eta,"):
            idx = prefix + "n,"
            nodes = any(
                rf"\sum_{{{j}=1}}^{{B+1}}\hatf_{{{idx}{j}}}(f_{{{idx}{j}}}-1)" in t
                for j in ("b", "c", "j")
            )
            cur = rf"-\frac{{\hatf_{{{idx}b}}}}{{\sqrt{{M}}}}\eta_n"
            nxt = rf"-\frac{{\hatf_{{{idx}b+1}}}}{{\sqrt{{M}}}}\eta_n"
            shared = (r"\frac{1}{\sqrt{M}}[", rf"-\hatf_{{{idx}b}}\eta_n]")
            shared_scale = re.escape(shared[0]) + r"[^=\]]+" + re.escape(shared[1])
            if (nodes and re.search(r"J_\{n,b\}\^\\psi=[^=]*(?:" + re.escape(cur)
                                    + r"[,;.]|" + shared_scale + ")", t)
                    and re.search(r"J_\{n,b\}\^\{\\psi'\}=[^=]*" + re.escape(nxt) + r"(?:[,;.]|-c_)", t)
                    and re.search(r"\\sum_\{b=1\}\^B[\[(]+[^=]*J_\{n,b\}\^\\psi[^=]*"
                                  r"J_\{n,b\}\^\{\\psi'\}", t)
                    and not re.search(r"\\(?:delta|mathbf1|mathbb1)_\{b,?=?B\}|\\begin\{cases\}", t)):
                errors.append("LEARNED_NODE: the B+1 learned nodes have one constraint each. Count each interior response once. Restrict the extra successor response to b=B and keep the eta update on every transition.")
                break
    return errors


def _path_action_errors(t: str) -> list[str]:
    """Reject explicit matrix and path-measure substitutions in the D split."""
    errors = []
    # Scalar products and entries are unaffected. Here each summed term is an
    # outer product and the two inputs are independent coefficient families.
    def mixed(left: str, right: str) -> str:
        return (r"\sum_{p,p',s,t}" + left + r"_p^z(s)K_z(s,t)("
                + right + r"_{p'}^z(t))^\top")

    missing_transpose = mixed(r"\alpha", r"\beta") + "=" + mixed(r"\beta", r"\alpha")
    if (re.search(re.escape(missing_transpose) + r"(?=[,.;]|$)", t)
            and r"\alpha_{p,i}^z(s)" in t and r"\beta_{p,a}^z(s)" in t):
        errors.append("MIXED_TRANSPOSE: swapping the two coefficient families transposes their outer product. Transpose the full reversed sum or compare entries i,a and a,i.")
    if (r"\Lambda_{Q,ac}^{(z)}=Q_{ac}^{(z)}" in t
            and re.search(r"S_\{AC\}\^\{\(z\)\}=-B[^;=]*\\langleD,\\Lambda_Q\^\{\(z\)\}\\rangle", t)):
        errors.append("PATH_SPLIT: contract D with Q in the microscopic term. The conjugate Lambda_Q is independent of Q.")
    # A raw path exponent still containing the integration variables cannot be
    # substituted for the log of its integral.
    if (r"S_{tot}^{NGQ}=iS_{kin}^{NGQ}+\sum_{n=0}^LJ_n^\topX_n+S_{pair}^{NGQ}" in t
            and (r"Z_{NGQ}[J]=\exp(S_{tot}^{NGQ})" in t
                 or r"\lnZ_{NGQ}[J]=S_{tot}^{NGQ}" in t)):
        errors.append("PATH_MEASURE: the action still depends on the path X. Integrate its exponential over the path and response variables before taking the logarithm.")
    return errors


def audit_fourier(spec: RLConfigSpec, stage: str, compact: str) -> list[str]:
    """Check an explicit expression. Do not require any particular notation."""
    if stage == "Step01":
        interval = re.search(r"\\hatX_n=\([^();]*\)[,;]*n=0,\\[lc]dots,([LT])(?=[,;.]|$)", compact)
        if interval:
            terminal = interval[1]
            # Independent physical and Fourier paths have different lengths.
            # Allow an explicitly restricted integration or pinned terminal value.
            if (rf"\sum_{{n=0}}^{{{terminal}-1}}" in compact and r"\hatX_n^\top(X_{n+1}" in compact
                    and r"\intD\hatX" in compact and rf"D\hatX=\prod_{{n=0}}^{{{terminal}-1}}" not in compact
                    and rf"\hatX_{terminal}=0" not in compact):
                return ["RESPONSE_RANGE: one Fourier variable is integrated per update. "
                        "End the response path before the terminal state and its source."]
        return []
    if stage == "Step06" and spec.behavior == "D":
        return _path_action_errors(compact)
    if stage not in ("Step02", "Step03"):
        return []
    t = re.sub(r"\\(?:widehat|hat)\{([A-Za-z]|\\\w+)\}", r"\\hat\1", compact)
    t = re.sub(r"\\dd(?=\\|[A-Zaf])", "d", t)
    t = t.replace(r"^{\prime}", "'").replace(r"\widehat", r"\hat")
    t = t.replace(r"^{\psi\top}", r"^\psi").replace(r"^{\psi'\top}", r"^{\psi'}")
    t = t.replace(r"^{\psi}", r"^\psi")
    errors = []
    if re.search(r"(?:^|;)1=\\prod_\{n=0\}\^\{[LT]-1\}\\delta\^N\(", t):
        errors.append("DIRAC_UNIT: a product of Dirac deltas is a distribution. Integrate over the constrained new coordinates before setting it equal to one.")
    if re.search(r"(?:^|;)1=\\int\\frac\{d\\hat(\\Delta|\\tau|f)_\{n,b\}\}\{2\\pi\}"
                 r"e\^\{i\\hat\1_\{n,b\}\[[^;=]*?\]\}(?:[,.;]|$)", t):
        errors.append("DIRAC_UNIT: integrating a Fourier response alone produces a delta. Include the corresponding primal field integral in an identity equal to one.")
    if (r"\prod_{n,b}" in t and re.search(
            r"\\prod_\{n,b\}(?:\\delta_(?:\{\\\w+\}|F))+\\delta_w\\delta_\\pi\\delta_\\mu", t)
            and r"w_{n+1}-w_n-" in t and r"\sum_{b=1}^B" in t):
        errors.append("BATCH_DELTA: multiply the global parameter deltas once per n. Only local field constraints belong inside the sample product.")
    terminal = re.search(r"\\sum_\{n=0\}\^([LT])\\hatw_n\^\\top\(w_\{n\+1\}-w_n\)", t)
    if (terminal and rf"\sum_{{n=0}}^{terminal[1]}J_n^\topX_n" in t
            and not re.search(r"(?:X|w)_\{[LT]\+1\}", t)):
        errors.append("TERMINAL_UPDATE: summing the update residual through the final source index introduces an extra successor. Stop response sums one index before the terminal source.")
    if stage == "Step03":
        if re.search(r"\\delta(?:\^d)?\(Z\)=\\int_\{R\^d\}d\^d\\hatz\\exp\(\\hatz\^\\topZ\)", t):
            errors.append("FOURIER_PHASE: real-axis Fourier inversion requires an imaginary phase and normalized measure.")
        if re.search(r"J_\{n,b\}\^\{?\\(?:phi|psi)'?\}?:-=", t):
            errors.append("CURRENT_ASSIGNMENT: replace the malformed :-= operator by := and retain the sign of the current.")
        for f in (r"\phi", r"\psi"):
            j = r"J_{n,b}^"
            factor = j + "{" + f + r"\top}" + f
            if (j + "{" + f + "'}=" in t and
                    factor + "(s_{n,b})+" + factor + "(s'_{n,b})" in compact):
                errors.append(f"SUCCESSOR_CURRENT: the expansion repeats the current {f} coefficient at s'. Use its separately defined primed current at the successor.")
        raw = re.search(r"D\\hatX=\\prod_\{n=0\}\^\{L-1\}\[?d(?:\^N)?\\hatw_n"
                        r"d(?:\^M)?\\hat\\theta_n\^\\pi", t)
        if (raw and r"2\pi" not in t and not re.search(r"absorbed|normalized|\\propto", t, re.I)
                and (r"\intD\hatX\exp(i\sum" in t or r"Z[J]=\intDXD\hatX" in t)):
            errors.append("FOURIER_MEASURE: the explicit raw d-hat measures in this equality need one factor 1/(2 pi) per real response component.")
    errors.extend(_field_errors(spec, t))
    return errors
