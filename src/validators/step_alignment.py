"""Explicit changes in the meaning of a symbol between adjacent D steps.

Inputs use operator_alignment._compact notation. The checks compare actual
definitions. They do not require a particular kernel name or saddle notation.
"""
from __future__ import annotations

import re


def tracking_law(stage: str, sampling: str, t: str) -> list[str]:
    """Check an explicit block product or probability claim with tracking D."""
    errors = []
    # A scalar update is valid on the two offsets. The same 2-by-2 block
    # cannot act directly on the two M-vectors in a specified N+2M matrix.
    if (stage == "Step01" and "N+2M" in t
            and r"\mathbf{M}_n=\begin{pmatrix}1-\eta_\pi\lambda\eta_\pi\lambda;\eta_\mu1-\eta_\mu\end{pmatrix}" in t
            and r"\mathbf{K}_n=\begin{pmatrix}I_N0;0\mathbf{M}_n\end{pmatrix}" in t
            and r"X_{n+1}=\mathbf{K}_nX_n" in t
            and not re.search(r"\\otimesI_M|componentwise|coordinatewise|blockshorthand", t, re.I)):
        errors.append("TRACKING_WIDTH: lift the two-policy matrix to M_n tensor I_M on the "
                      "N+2M vector. Keep the scalar offset pair unlifted.")
    if sampling not in ("M", "T"):
        return errors
    # A conditional mass on the *full* path must vanish off the event.
    # A bridge on the remaining coordinates has a different sample space.
    if re.search(
        r"\(s_\{n,1:B\+1\}\|s_\{n,([a-z])\}=s\)=\\frac\{p_0\(s_\{n,1\}\)"
        r"\\prod_\{b=1\}\^BP_\{\\mu_n\}\(s_\{n,b\+1\}\|s_\{n,b\}\)\}"
        r"\{p_\{n,\1\}(?:\^\{(?:traj|roll)\})?\(s\)\}(?!\\(?:mathbf|delta|mathbb))", t
    ):
        errors.append("BRIDGE_SUPPORT: include the conditioning indicator in the full "
                      "path mass. Sum over all paths to check unit normalization.")
    # Equality is possible at initialization, e.g. q_mu = p0 in E1 with
    # coincident centered policies. A generic inequality is not universal.
    q = r"q_\{\\mu_n\}(?:\^\\top)?"
    p = r"p_\{n,b\}(?:\^\{(?:traj|roll)\})?(?:\^\\top)?"
    for match in re.finditer(rf"{p}\\ne(?:q)?{q}|{q}\\ne(?:q)?{p}", t):
        context = t[max(0, match.start() - 65):match.end() + 65]
        if not re.search(r"ingeneral|typically|generically|maydiffer|assuming|\\text\{if", context, re.I):
            errors.append("PATH_MARGINAL: the rollout marginal need not equal q_mu, "
                          "but may coincide. State the marginal or qualify the inequality.")
            break
    # When the pre-batch policy is random the endpoints alone do not fix
    # its transition matrix. Allow a stated frozen-kernel convention.
    if (re.search(r"P(?:_\{bridge\})?\(s_\{n,b\}=s\|(?:s_\{n,1\}(?:=u)?,s_\{n,B\+1\}(?:=v)?|s_1,s_2)"
                  r"\)=\\frac\{\(?P_\{\\mu_n\}\^\{b-(?:1|b_1)\}", t)
            and not re.search(r"frozen|pre-?batch|pre-?update|given(?:X|\\mu)|"
                              r"fixed(?:kernel|fields|policy|behavior|X|\\mu)", t, re.I)):
        errors.append("BRIDGE_POLICY: condition the endpoint bridge on the current pre-batch "
                      "fields or policy too. Use the quotient for positive endpoint mass.")
    return errors


def circular_covariance(prop: str, goals: str, sampling: str) -> list[str]:
    """Identify two known cancellations that never use the requisite law.

    Match only free quantities in the affected claims. A disjoint identity
    may legitimately include the same subtraction after deriving the law.
    """
    errors = []
    body = " ".join(goals.split())
    # The old theorem quantified an independent Pnext and only returned it
    # after subtracting and adding back the same propagated covariance.
    if (re.search(r"\bPnext\s*:\s*Mat\b", prop)
            and re.search(r"\blet residual := mat_sub Pnext \(mat_mul\b", body)
            and re.search(r"\bPnext (\w+) (\w+) = mat_mul [^=]+? \+ residual \1 \2\b", body)
            and not re.search(r"\bmat_mul \w+ \w+ \(mat_trans J\)|\bmat_mul \w+ J P\b", body)):
        errors.append("COV_RESIDUAL: derive the response residual from the covariance and "
                      "cross moments in arbitrary dimension. An independent Pnext cancels out.")
    # The old scalar rearrangement is true even with a product of *global*
    # means in place of the conditional off-diagonal moment.
    if (sampling == "I" and re.search(r"\bQ1\s+pair\s+meanprod\s*:\s*(?:ℝ|R)", prop)
            and "(Q1-meanprod)/B+(1-1/B)*(pair-meanprod)=(Q1-pair)/B+(pair-meanprod)"
            in body.replace(" ", "")
            and not re.search(r"\bsumN (\w+) \(fun (\w+) (?:=>|↦) sumN \1 \(fun (?!\2\b)(\w+) "
                              r"(?:=>|↦) [^=]*?\b(\w+) \2\b[^=]*\*[^=]*\b\4 \3\b", body)):
        errors.append("IID_PAIR: derive the off-diagonal conditional moment from the "
                      "two-draw product law, then average over X before centering.")
    return errors


def detached_fields(t: str) -> bool:
    """A field integral already closed on 1 cannot bind a later update."""
    # Follow the dependence Delta -> F^w -> G^w -> delta_w -> K^param.
    # A separately normalized field identity alone is valid.
    return all(re.search(pattern, t) for pattern in (
        r"J_n\^\{field\}=\\prod_\{b=1\}\^B\\int(?:\\dd|d)\\Delta_\{n,b\}[^;=]*\\delta_",
        r"F_\{n,b\}\^w=[^;=]*\\Delta_\{n,b\}",
        r"G_n\^w=\\sum_\{b=1\}\^BF_\{n,b\}\^w",
        r"\\delta_\{w,n\}=\\delta[^;=]*-G_n\^w\)",
        r"K_n\^\{param\}=\\delta_\{w,n\}",
        r"Z\[J\]=[^;]*K_n\^\{param\}J_n\^\{field\}",
    ))


def repeated_kernel(prev: str, t: str) -> bool:
    """Identify the actual integrated kernel and its local factor in Step02."""
    # Capture only an integral over local fields with an explicit parameter
    # kernel times a per-draw product. A definition D_tot = D_param * D_field
    # or a bare differential on the left makes no such assertion.
    for m in re.finditer(
        r"(?P<total>[A-Z]_n\^\{(?:tot|total|all)\})=\\int[^;=]*?"
        r"(?:\\dd|d)(?:\\Omega_n|\\Delta_\{n,b\}|\\ell_n)[^;=]*?"
        r"[A-Z]_n\^\{param\}(?P<local>\\prod_\{b=1\}\^B[A-Z]_\{n,b\})", prev
    ):
        total, local = m["total"], m["local"]
        if total + "=" in t:  # locally redefined notation
            continue
        for product in (total + local, local + total):
            if re.search(r"=" + re.escape(product) + r"(?=[.,;]|$)", t):
                return True
    return False


_INDEX = r"(?:_(?:\{[a-z,]+\}|[a-z]))?"
_STAR = r"\^(?:\*|\{\*\})"


def saddle_error(prev: str, t: str) -> str | None:
    """Keep unstarred path identities valid, including before expectations."""
    prev = prev.replace(r"\widehat", r"\hat")
    t = t.replace(r"\ast", "*")
    if not all(re.search(x + _INDEX + r"=(?:[HU]" + _INDEX + r"=)?(?:\\hat\{?X|X)", prev)
               or re.search(x + _INDEX + "=" + x.upper() + _INDEX + r"[,;.]", prev)
               for x in ("h", "u")):
        return None
    # H*=h=<XX> reuses the single-path h. H*=<h>, H*=bar h and H*=h*
    # are legitimate, as is an explicit new definition h:=<XX>.
    for x in ("h", "u"):
        name = x.upper()
        lhs = name + "(?:" + _INDEX + _STAR + "|" + _STAR + _INDEX + ")"
        if (re.search(lhs + "=" + x + _INDEX + r"(?=[,;.=]|$)", t)
                and not re.search(r"(?<![=A-Za-z])" + x + _INDEX + r"=(?:\\langle|E[\[(])", t)):
            return (f"{name}* is equated to path variable {x} from Step06. "
                    f"Use its saddle average <{x}> or define a distinct averaged variable.")
    # The path constraints alone are not the three primal saddle equations.
    # Only flag an explicitly mixed presentation with all three dual means,
    # a pathwise stationarity implication, and no primal averages.
    if (re.search(r"\\delta(?:_\\Lambda)?S[^;=]*=0[^=]*\\Longrightarrow;?H=h[,;]+U=u[,;]+Q=(?:Q_F|F)[,;.]", t)
            and all(re.search(r"\\Lambda_(?:\{" + x + r",[a-z,]+\}|" + x + ")" + _STAR
                              + r"=[^;=]*\\langle", t) for x in "HUQ")
            # A later contraction Lambda_H*:H* is not an equation for H*.
            and not re.search(r"(?<![_A-Za-z])H(?:"
                              + _INDEX + _STAR + "|" + _STAR + _INDEX + "|" + _INDEX
                              + r")=(?:\\langle|E|\\bar)|\\langle[hH]", t)):
        return ("The multiplier variation gives the single-path constraints only. Include "
                "the three primal averages H*=<h>, U*=<u> and Q*=<F> for the defined path block F.")
    return None
