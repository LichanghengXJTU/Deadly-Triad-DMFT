"""Explicit contradictions in the tracked-policy closure, independent of notation checks."""
from __future__ import annotations

import re


def audit_closure(spec, stage, t):
    if spec.behavior != "D":
        return []
    errs = []
    if stage == "Step08" and not spec.has_emphatic_trace:
        if (re.search(r"\|X_n,\(s_\{n,b\},a_\{n,b\}[^;]+?\\simN\(", t)
                and re.search(r"w_n\^\\topw_n|\\theta_n\^\\mu-\\theta_n\^\\pi", t)):
            errs.append("REALIZED_PATH: At fixed parameters and features the TD and gap are determined by the realized edge. "
                        "Apply the affine Gaussian map at fixed test arguments before weighting by the path.")
        if (re.search(r"Q_\{ac,n\}\^\*=[^;]*K_\{ac\}\(", t)
                and re.search(r"Q_\{ac,n\}\^\*K_\{ac\}", t)):
            errs.append("GRAM_TWICE: The force moment already contains a Gram contraction. "
                        "Form the conditional covariance of the centered batch in the same coordinates as X.")
    if stage == "Step09":
        # A variance threshold appears only after integrating the Gaussian field.
        if re.search(r"(?:Var\(m_\\pi-m_\\mu\)|Var\(m_\{\\pi,n\}\(s\)-m_\{\\mu,n\}\(s\)\))="
                     r"(?:V|C)_\{\\pi\\pi\}(?:\(s,s\))?\+(?:V|C)_\{\\mu\\mu\}(?:\(s,s\))?(?:;|,|$)", t):
            errs.append("GAP_CROSS: Subtract both mixed covariances in the policy gap.")
        if re.search(r"E_?[^;=]{0,28}\[\\rho\^2\|\\tau\]=[^;]*?\\exp\(\\frac\{\\tau\^2\}\{h-2", t):
            errs.append("CONDITIONAL_MOMENT: At a fixed gap the exponent has denominator h. "
                        "The variance correction appears only after Gaussian averaging.")
    if stage == "Step11" and spec.has_emphatic_trace:
        if re.search(r"(?:\\Vert|\\lVert|\\\|)\(?c_\{w,n,q\},c_\{\\pi,n,q\}", t):
            errs.append("NGQ_WEIGHT: Use only |F| and the critic Gram norm to form hinge weights.")
        if re.search(r"q_\*=\\max\([^)]+(?:1-\\frac\{\\ln2\}\{Q\}|1-\\ln2/Q)", t):
            errs.append("NGQ_TAIL: Use the microscopic trajectory count in the quantile level.")
    return errs
