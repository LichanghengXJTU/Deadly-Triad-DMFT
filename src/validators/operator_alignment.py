"""Reject concrete operator contradictions before a solve or a checkpoint reuse.

The text checks recognize explicit counterexamples. They neither certify arbitrary
TeX nor test the accuracy of a closure. The proof kernels and independent review
are still required.
"""
from __future__ import annotations

import ast
import hashlib
import json
import re
from functools import lru_cache
from pathlib import Path

from core.config_catalog import ConfigCatalog, RLConfigSpec
from validators.terminal_response import response_error

_REPO = Path(__file__).resolve().parents[2]


def _compact(tex: str) -> str:
    """Normalize presentation commands, keeping indices and equation boundaries."""
    tex = re.sub(r"(?<!\\)%[^\n]*", "", tex)
    tex = tex.replace(r"\\", ";")
    tex = re.sub(r"\\(?:left|right|[Bb]igg?[lr]?|cdot|[,;! ])|&", "", tex)
    tex = re.sub(r"\\(?:mathrm|mathcal|mathbb|operatorname)\{([A-Za-z]+)\}", r"\1", tex)
    tex = re.sub(r"\\(?:qquad|quad)", ";", tex)
    tex = re.sub(r"\s+", "", tex).replace(":=", "=").replace(r"\mid", "|")
    tex = re.sub(r"\\[dt]frac", r"\\frac", tex).replace(r"\varepsilon", r"\epsilon")
    tex = re.sub(r"([_^])\{([A-Za-z0-9]|\\(?:pi|mu|phi|top))\}", r"\1\2", tex)
    return tex.replace(r"\bar{b}", r"\barb").replace(r"\bar{X}", r"\barX")


def _wrong_ratio(text: str, language: str) -> bool:
    """A Gaussian density ratio does not have the universal mixture cap."""
    if language == "tex":
        return bool(re.search(
            r"\(1-\\epsilon\)(?:L|\\pi|P_\\pi|P_\{\\pi|\\frac\{\\sigma_\\mu)"
            r"|(?:0?\.75|\\frac\{3\}\{4\})(?:L|\\pi)[^;=]{0,60}\+(?:0?\.25|\\frac\{1\}\{4\})"
            r"|\\rho[^;=]{0,60}(?:\\leq?|<|\\in\(0,)(?:\\frac\{4\}\{3\}|\\frac43|4/3(?!\d))"
            r"|\\frac\{4L\}\{3L\+1\}", text))
    if language == "lean":
        text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    else:
        text = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
    return bool(re.search(
        r"eq43_behavior_B_mixture_importance_ratio"
        r"|(?:rho|ρ)[^=;\n]{0,60}(?:<=?|≤)\s*\(?\s*4\s*/\s*3(?!\d)"
        r"|4\s*\*\s*L\s*/\s*\(\s*3\s*\*\s*L\s*\+\s*1\s*\)", text, re.I))


def _evolution(t: str) -> list[str]:
    errors = []
    # If a separate L already multiplies the mean, b may legitimately be E[G].
    full_drift = re.search(r"=\\barX_n(?:\^\{macro\})?\+\\barb_n", t)
    if full_drift and re.search(r"\\barb(?:_\{\\mu,n\}|_n\^\\mu)=0(?!\d|\.\d)", t):
        errors.append("D_TRACKING: total drift of the behavior block must include eta_mu*(theta-beta).")

    if re.search(r"[\[(]I\+A_n[\])]P_n|A_\{dyn,n\}=I\+A_n", t):
        for sector, bad in ((r"\\mu", r"\(1-\\eta_\\mu\)I|I-\\eta_\\mu"),
                            (r"\\pi", r"\(1-\\eta_\\pi\\lambda\)I|I-\\eta_\\pi\\lambda|\\eta_\\pi\(1-\\lambda\)I")):
            block = rf"(?:A|A_n|\(A_n\))[_^]\{{{sector},?{sector}(?:,n)?\}}"
            if re.search(rf"{block}=(?:{bad})", t):
                errors.append(f"DOUBLE_IDENTITY: I+A_n requires the increment Jacobian in the {sector} diagonal block.")

    if full_drift and re.search(r"Q_n\^\{\(1\)\}-\\barb_n\\barb_n", t):
        # A zero behavior component of a random force is correct. It contradicts
        # full-drift centering only when Q itself omits the deterministic term.
        zero_q = re.search(r"Q_\{[^}]*\\mu[^}]*\}\^\{\(1\)\}=0", t)
        zero_force = re.findall(r"(\\xi|[FGgY]|\\widetilde\{Y\})_\{\\mu,n(?:,b)?\}=0", t)
        if re.search(r"\\xi_n=\(\\xi_\{w,n\},\\xi_\{\\pi,n\},0\)", t):
            zero_force.append(r"\xi")
        moments = re.findall(r"Q_n\^\{\(1\)\}=([^;]+)", t)
        mismatch = any(
            (re.search(r"E[^\[]*\[(?:\\tilde\{)?"+re.escape(force)+r"\}?_", q)
             and "+" not in q)
            or (q.startswith(r"\barb_n\barb_n^\top+") and "Cov" in q and force+"_" in q
                and r"-A_nP_n" in t)
            for force in zero_force for q in moments
        )
        if zero_q or mismatch:
            errors.append("COV_CENTER: Q uses only the stochastic force but subtracts the full tracking drift or Jacobian. Use X'=LX+G and propagate both cross covariances, or use total increments consistently.")

    if re.search(r"\\barb_\{(?:w|\\pi),n\}=\\frac\{\\eta_[^}]+\}\{B\\sqrt\{[MN]\}\}E[^;=]*\\rho_\{n,1\}", t):
        errors.append("BATCH_MEAN: a single-draw expectation already equals the IID batch mean. Remove the extra 1/B.")
    quadratic = r"\\psi\(s\)\^\\topP_\{(?:\\theta_)?\\mu,?(?:\\theta_)?\\mu,n\}(?:\^\{macro\})?\\psi\(s\)"
    variance = r"v_\{\\mu,n\}[^;=]*=(?:\\sigma_\\mu\^2\+)?"
    if (re.search(r"Cov\(\\sqrt\{N\}\(X(?:_n|_\{i,n\})-", t)
            and re.search(variance + rf"(?:\\frac\{{{quadratic}\}}\{{M\}}|(?:\\frac\{{1\}}\{{M\}})?{quadratic})(?=[,;.]|$)", t)):
        errors.append("FIELD_SCALE: P=Cov(sqrt(N)*X) implies variance psi^T P psi/(M*N) for a 1/sqrt(M) field.")
    if re.search(r"(?:^|[;,])(?:N=M=S=128|D_\{span\}=N\+[2-5]M=[3-6]S)", t):
        errors.append("WIDTH: N and M are feature widths. Use S=128 only for state coordinates, keeping the two dimensions distinct.")
    if (r"D_{\mu_n}=I-P_{\mu_n}^\top+" in t and
            re.search(r"\\frac\{\\partialq_\{\\mu_n\}\}\{\\partial[^;=]+=-D_\{\\mu_n\}\^\{-1\}\((?:\\frac\{)?\\partialP_", t)):
        errors.append("STATIONARY_SIGN: D=I-P^T+11^T/S implies D*dq=(dP)^T q with a positive sign.")
    return errors


def _micro_sampling(spec: RLConfigSpec, t: str, source: str) -> list[str]:
    """model.cuh::model_step and train_kernels.cu::train, with 1-based batch slots."""
    errors = []
    # Only E1's realized reward is a function of the current state and action.
    # The compact r_{n,b} notation also denotes a realized transition sample.
    reward = r"r(?:_\{n,b\})?\(s(?:_\{n,b\})?,a(?:_\{n,b\})?\)"
    if re.search(r"(?:\\Delta(?:_\{n,b\})?|r_\{n,b\})=" + reward, t):
        errors.append("REWARD_NEXT: E2 and E3+/- use the sampled successor. Write r_{n,b} or r(s,a,s') in the TD residual.")

    if (spec.sampling == "M" and r"\theta_0" in t and r"s_{1,1}\simp_0" in t
            and "s_{n+1,1}=s_{n,B+1}" in t and "s_{0,1}" not in t):
        errors.append("MARKOV_START: with n=0 initial parameters and M carryover, sample s_{0,1} from p_0. The next batch inherits its state.")
    # In math mode a plain newline gives no visual separator. A split at an
    # actual binary operator, or a new M entry, remains valid.
    lines = source.splitlines()
    for line, (lhs, rhs) in enumerate(zip(lines, lines[1:]), start=2):
        left, right = _compact(lhs), _compact(rhs)
        if ((left.endswith((r"\sqrt{M}", r"\sqrt{M}}")) and right.startswith(r"\tau_{n,b}="))
                or (left.endswith((r"\sqrt{N}", r"\sqrt{N}}")) and right.startswith(r"a_{n,b}\sim"))
                or (left.endswith(r"s_{n,1}\simp_0") and right.startswith(r"\mu_n(a|s)="))
                or (left.endswith((")da", r")\dda")) and right.startswith(r"s_{n,1}\simp_0"))):
            errors.append(f"TEX_JOIN: a bare newline before line {line} merges expressions. "
                          f"Insert ,\\quad before {right[:20]}")
    if not spec.has_emphatic_trace:
        return errors

    def starts_at_interest(index: str) -> bool:
        first = "F_{" + index + ",1}"
        state = "s_{" + index + ",1}"
        choices = [f"i({state})", f"i_{index}({state})"]
        if spec.objective == "B":
            choices.append(r"1-\gamma")
        else:
            choices.append(r"\frac{(1-\gamma)p_0(" + state + r")}{q_{\mu_" + index + "}(" + state + ")}")
        return any(first + "=" + x in t or x + "=" + first in t for x in choices)

    handoff = any(law in t for law in (
        "F_{n+1,1}=F_{n,B+1}", "F_{n,1}=F_{n-1,B+1}",
        "F_{n,B+1}=F_{n+1,1}", "F_{n-1,B+1}=F_{n,1}",
        r"F_{n+1,1}=i_n(s'_{n,B})+\gamma\rho_{n,B}F_{n,B}",
    )) or bool(re.search(r"F_\{n\+1,1\}\)=\(s[^;=)]*,F_\{n,B\+1\}\)", t))
    if spec.sampling == "T" and (not starts_at_interest("n") or handoff):
        errors.append("TRACE_RESET: T restarts each path at F_{n,1}=i_n(s_{n,1}). Do not carry the previous trace.")
    if spec.sampling == "M":
        if not any(starts_at_interest(i) for i in ("0", "1")):
            errors.append("TRACE_INIT: M starts once at F_{0,1}=i_0(s_{0,1}).")
        if not handoff or starts_at_interest("n"):
            errors.append("TRACE_CARRY: M continues F_{n+1,1}=F_{n,B+1} without restarting the trace.")
    return errors


def audit_micro_symbols(spec: RLConfigSpec, symbols: list[dict]) -> list[str]:
    """Catch wrong operator definitions retained in the glossary after a TeX repair."""
    if spec.behavior != "D":
        return []
    if not isinstance(symbols, list) or any(not isinstance(row, dict) for row in symbols):
        return ["[Micro/symbols] Invalid list of symbol definitions."]
    errors = []
    for row in symbols:
        symbol = _compact(str(row.get("symbol", "")))
        meaning = str(row.get("meaning", ""))
        if re.fullmatch(r"q_(?:\{\\?mu_n\}|\\?mu_n)(?:\(s\))?", symbol):
            if (re.search(r"\bdiscounted[ -]+(?:(?:state|behavior|policy)[ -]+){0,3}"
                          r"(?:occupancy|distribution|density|law|visitation)\b", meaning, re.I)
                    and not re.search(r"\b(?:not|never|stationary|unlike)\b", meaning, re.I)):
                errors.append(f"[Micro/symbols] BEHAVIOR_LAW: define {symbol} as the stationary law of the current behavior policy.")
    return errors


def _conclusions(prop: str, premises: list[str] | None = None) -> list[str]:
    """Separate conclusions from binders and the left sides of implications."""
    s = prop.strip()
    depth = 0
    outer = s.startswith("(")
    conjunctions = []
    for match in re.finditer(r"[()\[\]{}⟨⟩,]|→|->|∧|/\\", s):
        op = match.group()
        if op in "([{⟨":
            depth += 1
        elif op in ")]}⟩":
            depth -= 1
            if outer and depth == 0 and match.end() == len(s):
                return _conclusions(s[1:-1], premises)
            if depth == 0:
                outer = False
        elif depth == 0:
            if op == "," and re.match(r"(?:∀|forall\b)", s):
                if premises is not None:
                    premises.extend(re.split(r"\)\s*(?=\(\s*\w+\s*:)", s[:match.start()]))
                return _conclusions(s[match.end():], premises)
            if op in ("→", "->"):
                if premises is not None:
                    premises.append(s[:match.start()])
                return _conclusions(s[match.end():], premises)
            if op in ("∧", "/\\"):
                # A final unparenthesized universal quantifier owns the rest
                # of the proposition, including implications inside it.
                tail = s[match.end():].lstrip()
                if re.match(r"(?:∀|forall\b)", tail):
                    return _conclusions(s[:match.start()], premises) + _conclusions(tail, premises)
                conjunctions.append(match)
    if not conjunctions:
        return [s]
    parts = []
    start = 0
    for sep in conjunctions:
        parts.extend(_conclusions(s[start:sep.start()], premises))
        start = sep.end()
    return parts + _conclusions(s[start:], premises)


def _referenced_definitions(clean: str, goals: str, language: str) -> str:
    """Include only definitions reachable from the selected part of a theorem."""
    if language == "coq":
        pairs = re.findall(r"\b(?:Definition|Fixpoint)\s+(\w+)\b[^.]*?:=([\s\S]*?)\.(?=\s|$)", clean)
    else:
        pairs = re.findall(
            r"(?m)^[ \t]*(?:(?:private|noncomputable|protected)\s+)*(?:def|abbrev)\s+(\w+)\b"
            r"[\s\S]*?:=([\s\S]*?)(?=^[ \t]*(?:@\[|#|(?:private\s+|noncomputable\s+)?"
            r"(?:def|abbrev|theorem|lemma|end|namespace|section|open)\b)|\Z)", clean)
    definitions = dict(pairs)
    pending = set(re.findall(r"\w+", goals)) & definitions.keys()
    while pending:
        body = definitions.pop(pending.pop())
        goals += "\n" + body
        pending.update(set(re.findall(r"\w+", body)) & definitions.keys())
    return goals


def _tracking_cross_terms(goals: str) -> bool:
    """Look for the two distinct mixed products in the centered expansion.

    The kernels check equality. Here we check the coverage of the expansion
    even when the factors are commuted or the tracking map is written inline.
    """
    norm = goals.lower().replace("_", "").replace("η", "eta").replace("π", "pi").replace("μ", "mu")
    if not all(re.search(rf"\beta{sector}\b", norm) for sector in ("pi", "mu")):
        # Allow e.g. (1-r*l)*x+r*l*y and s*x+(1-s)*y. Require the
        # off-diagonal occurrence as well as the complementary coefficient.
        compact = re.sub(r"\s+", "", norm)
        rates = {r for r in re.findall(r"\(1-(\w+(?:\*\w+)?)\)", compact)
                 if r+"*" in compact}
        rates.update(re.findall(r"\+(\w+(?:\*\w+)?)\*\(\w+-\w+\)", compact))
        if len(rates) < 2:
            return False
    # An already factored (a+g)*(b+h) is insufficient: inspect additive terms
    # on the expanded side. Parenthesized scalar factors may be nested.
    factor = r"(?:\w+|\((?:[^()]|\([^()]*\))*\))"
    products = re.findall(rf"({factor})\s*\*\s*({factor})", norm)
    edges: dict[str, set[str]] = {}
    for left, right in products:
        for u, v in ((left, right), (right, left)):
            if u.isidentifier() and u != v:
                edges.setdefault(u, set()).add(v)
    # Infer all four names from the factored side when they are arbitrary.
    for a, g, b, h in re.findall(
        r"\(\s*(\w+)\s*\+\s*(\w+)\s*\)\s*\*\s*\(\s*(\w+)\s*\+\s*(\w+)\s*\)", norm
    ):
        if len({a, g, b, h}) == 4 and all({b, h} <= edges.get(v, set()) for v in (a, g)):
            return True
    # Both force coordinates occur in their product and in separate products
    # with the old-state coordinates. Allow gPi/gMu and similar spellings.
    for g, h in (("g", "h"), ("gpi", "gmu"), ("dg", "dh"), ("deltag", "deltah")):
        if h in edges.get(g, ()) and edges[g] - {h} and edges[h] - {g}:
            return True
    return False


def audit_proposition(spec: RLConfigSpec, stage: str, required_theorem: str,
                      source: str, language: str) -> list[str]:
    """Require the selected theorem to state the operator, not just mention it."""
    gaussian = spec.dmft_route == "GAUSSIAN_10_STEP"
    common = {"Step01", "Step03", "Step06", "Step07"}
    if spec.behavior != "D" or stage not in common | ({"Step02", "Step10"} if gaussian else {"Step09"}):
        return []
    if language == "coq":
        from validators.coq_validator import extract_coq_theorem_closed_prop as extract
        comment = r"\(\*(?:(?!\(\*|\*\))[\s\S])*\*\)"
    else:
        from validators.lean_validator import extract_lean_theorem_closed_prop as extract
        comment = r"/-(?:(?!/-|-/)[\s\S])*-/"
    clean = re.sub(r'"(?:\\.|[^"\\])*"', " ", source)
    while (stripped := re.sub(comment, " ", clean)) != clean:
        clean = stripped
    if language == "lean":
        clean = re.sub(r"--[^\n]*", " ", clean)
    prefix = f"[{stage}/{language}] "
    try:
        prop = extract(clean, required_theorem)
        premises: list[str] = []
        claims = _conclusions(prop, premises)
        goals = _referenced_definitions(clean, "\n".join(claims), language)
    except (ValueError, RecursionError) as exc:
        return [prefix + f"MAIN_CLAIM: cannot read {required_theorem}: {exc}"]
    if stage == "Step01":
        count = len(spec.active_sectors)
        fgf = "FGF_Z" + (str(count) if count != 3 else "")
        if not re.search(rf"\b{fgf}\b", goals) or not re.search(r"\bsumN\b", goals):
            return [prefix + f"FGF_MASS: prove {fgf} at zero source and the sumN Markov mass identity in the main conclusion."]
        # A completed square alone does not connect the two policy densities.
        def ratio_identity(claim: str) -> bool:
            statement = _referenced_definitions(clean, claim, language)
            densities = (re.search(r"\brho_from_densities\b", statement)
                         or len(re.findall(r"\b(?:gauss_pdf|gaussian_pdf|normal_pdf)\b", statement)) >= 2
                         or (len(re.findall(r"\bexp\b", statement)) >= 3 and "sqrt" in statement))
            return bool(densities and "=" in statement
                        and re.search(r"\b(?:rho_compact_R|rho_expanded_tau_xi|exp)\b", statement))

        if not any(ratio_identity(claim) for claim in claims):
            return [prefix + "DENSITY_RATIO: prove the tracking Gaussian density quotient equals its "
                    "compact or expanded exponential expression in the main theorem."]
    if stage in ("Step02", "Step03") and not re.search(r"\bsampleReward\b", goals):
        return [prefix + "SAMPLED_TD: use sampleReward in the main identity, not only a binder or helper lemma."]
    if stage in ("Step06", "Step07"):
        sums = len(re.findall(r"\bsumN\b", goals))
        if stage == "Step06" and (sums < 2 or (sums == 2 and "S_traj_single_exponent" in goals)):
            return [prefix + "PATH_SPLIT: retain both path sums in the main quadratic action identity."]
        if stage == "Step07":
            # A kernel-span projection also mentions two finite sums. Check for
            # the paired response entries U[a,i] * LU[a,i] in either order.
            pairing = re.search(
                r"\b\w+\s+(\w+)\s+(\w+)\b\s*\)?\s*\*\s*\(?\s*\w+\s+\1\s+\2\b", goals)
            if sums < 2 or not (pairing or re.search(r"\bfrob_inner\b", goals)):
                return [prefix + "CAUSAL_PAIR: sum the response pairing over both update and pre-update field indices."]
    if stage == "Step09":
        # A separate density identity and an unrelated sumN wq = 1 do not
        # prove the particle bound. Follow helper definitions in each clause.
        density = re.compile(r"\b(?:exp|rho_compact_R|rho_from_densities)\b")

        def density_bound(clause: str, weighted: bool) -> bool:
            expanded = _referenced_definitions(clean, clause, language)
            # A positivity premise is harmless. A nonnegative weighted
            # difference of the majorant and density already gives the claim.
            if not weighted and re.search(r"\b0\s*(?:≤|<=)", clause) and "sumN" not in expanded:
                return False
            return bool(density.search(expanded) and re.search(r"≤|<=|≥|>=", expanded)
                        and (not weighted or re.search(r"\bsumN\b", expanded)))

        if (re.search(r"\bh_?slack\w*\b", prop, re.I)
                or not any(density_bound(c, True) for c in claims)
                or any(density_bound(p, False) for p in premises)):
            return [prefix + "NGQ_BOUND: derive the weighted sumN inequality for the exponential ratio "
                    "from normalized nonnegative weights and bounded tau. Remove assumed ratio or slack bounds."]
    if stage == "Step10" and not _tracking_cross_terms(goals):
        return [prefix + "TRACKING_COV: include etaPi, etaMu and the centered expansion "
                "(a+g)*(b+h)=a*b+a*h+g*b+g*h before setting the behavior force h to zero."]
    if stage == "Step10":
        from validators.step_alignment import circular_covariance
        return [prefix + error for error in circular_covariance(prop, goals, spec.sampling)]
    return []


def audit_transition(spec: RLConfigSpec, stage: str, previous: str, current: str) -> list[str]:
    """Check adjacent certified formulas during generation and before execution."""
    if spec.behavior != "D" or not previous or stage not in ("Step03", "Step06", "Step07"):
        return []
    from validators.step_alignment import repeated_kernel, saddle_error
    prev, t = _compact(previous), _compact(current)
    if stage == "Step03" and repeated_kernel(prev, t):
        return ["[Step03/tex] DIRAC_PRODUCT: Step02 already integrated the local factors in the total "
                "kernel. Fourier inversion before that integration returns the parameter delta product "
                "times the local constraints. Integrate the local fields once to recover the total."]
    # Some valid path systems introduce the shared index set in Step05 and
    # explicitly pin its last response to zero only in Step06.
    if stage == "Step06" and (problem := response_error(stage, t, prev)):
        return ["[Step05-Step06/tex] " + problem]
    if stage == "Step07" and (problem := saddle_error(prev, t)):
        return ["[Step07/tex] SADDLE_MEAN: " + problem]
    return []


def audit_text(spec: RLConfigSpec, stage: str, text: str, language: str = "tex") -> list[str]:
    """Check one generated unit in isolation, returning repair feedback."""
    t = _compact(text) if language == "tex" else text
    errors = []
    if language == "summary":
        for role, actual in (("actor", spec.ka), ("critic", spec.kc)):
            if actual != "unit" and re.search(
                    rf"\b(?:keep|retain|uses?|and|with|the|both) (?:the )?unit {role}\b", text, re.I):
                errors.append(f"MULTIPLIER: {role} uses {actual} emphasis in {spec.config_id}.")
        return errors
    if stage == "Step08" and language == "tex":
        # At C=0 and nonzero mean the linear phase is still i k^T mu.
        # Treating the pseudoinverse as the inverse would drop that term.
        if (re.search(r"\\detC_n=0\\(?:Longrightarrow|Rightarrow)C_n\^(?:\{\+\}|\+)(?:[.;,]|$)", t)
                and "C_n^{-1}" in t and r"\mu_n" in t and r"\top" in t):
            errors.append("SINGULAR_PHASE: keep the full linear phase when C is singular. "
                          "Complete the inverse square only on nonsingular blocks.")
    if language == "tex" and (control := re.search(r"[\x00-\x09\x0b-\x1f\x7f]", text)):
        errors.append(f"TEX_ESCAPE: unexpected U+{ord(control.group()):04X} at offset {control.start()}. "
                      r"Double each TeX backslash in JSON, e.g. \\rho, \\theta and \\begin.")
    if language == "tex" and re.search(r"\\\\\\n\s*&", text):
        errors.append(r"TEX_ESCAPE: use a real line feed after the TeX row break. Remove the literal \n before &.")
    if (stage == "Step02" and spec.behavior == "D" and spec.dmft_route == "GAUSSIAN_10_STEP"
            and language in ("wls", "coq", "lean")):
        comments = r"/-.*?-/|--[^\n]*" if language == "lean" else r"\(\*.*?\*\)"
        active = re.sub(comments + r'|"(?:\\.|[^"\\])*"', " ", t, flags=re.S)
        if ((language == "wls" and re.search(r"\bwR\b", active))
                or not re.search(r"\bsampleReward\b", active)):
            errors.append("SAMPLED_TD: use an independent scalar sampleReward in the TD residual "
                          "identity. A projected reward vector omits transition-dependent rewards.")
    if spec.behavior != "B" and _wrong_ratio(t, language):
        errors.append(f"MIXTURE: behavior {spec.behavior} uses rho=pi/mu for a single Gaussian. Remove the B mixture and 4/3 cap.")
    if stage == "Step06" and spec.behavior == "D" and language == "wls":
        active = re.sub(r'\(\*.*?\*\)|"(?:\\.|[^"\\])*"', " ", t, flags=re.S)
        # A test at Lambda_Q = Q hides the erroneous Lambda_Q:D in S_AC.
        multiplier = r"\b(?:lam(?:bda)?q|lq)(?:phi|psi|\d+)?\b"
        block = r"\bq(?:phi|psi|\d+)?\b"
        assign = r"\s*(?:->|:>|:?=(?!=))\s*\(*\s*"
        if any(re.search(lhs + assign + rhs, active, re.I)
               for lhs, rhs in ((multiplier, block), (block, multiplier))):
            errors.append("PATH_SPLIT: verify with independent Lambda_Q. Do not substitute Q for it.")
    if language == "tex":
        if spec.behavior == "D":
            # Full means already include their offsets. A variance check alone
            # cannot detect the extra constant in the conditional second moment.
            compact = re.sub(r"[\s{}&]", "", t)
            gap = r"m_\\mu(?:,n)?\((?P<state>[^()=]+)\)-m_\\pi(?:,n)?\((?P=state)\)"
            offset = r"(?:\\beta_n|\(?b_\\mu,n-b_\\pi,n\)?)"
            lhs = r"\\tau(?:_n(?:,b)?)?(?:\([^()=]*\))?="
            if any(re.search(lhs + rhs, compact) for rhs in
                   (offset + r"\+" + gap, gap + r"\+" + offset)):
                errors.append("DOUBLE_OFFSET: subtract the two full policy means once. "
                              "At zero charges the initial gap must be delta_m.")
        # Formula slots are already in math mode. An isolated inline math
        # delimiter can also hide a missing opening parenthesis in a tuple.
        rows = re.split(r"\\\\", text)
        if any(re.search(r"\\[()]", row) for row in rows):
            errors.append("MATH_DELIMITER: remove inline math delimiters from display equations.")
        if any(re.search(r"\\exp\s*(?:\\left\s*)?[\[(][^\])]*&[^&]*\\text\{[^{}]*positive definite",
                         row, re.I) for row in rows):
            errors.append("HST_EXPONENT: put the definiteness condition outside the Gaussian exponent.")
        from validators.fourier_alignment import audit_fourier
        errors.extend(audit_fourier(spec, stage, t))
        if (spec.behavior == "D" and stage in ("Step01", "Step07")
                and not any(e.startswith("RESPONSE_RANGE:") for e in errors)
                and (problem := response_error(stage, t))):
            errors.append(problem)
        if spec.behavior == "D" and stage in ("Step01", "Step02", "Step03", "Step04", "Step05"):
            from validators.step_alignment import tracking_law
            errors.extend(tracking_law(stage, spec.sampling, t))
        if stage == "Step02" and spec.behavior == "D":
            from validators.step_alignment import detached_fields
            if detached_fields(t):
                errors.append("FIELD_SCOPE: G_n^w uses the local Delta. Integrate the parameter "
                              "kernel against the local field measure before eliminating that field.")
        from validators.closure_alignment import audit_closure
        errors.extend(audit_closure(spec, stage, t))
        if stage == "Micro" and spec.behavior == "D":
            errors.extend(_micro_sampling(spec, t, text))
        if spec.behavior == "D" and re.search(
            r"P_\{\\(pi|mu|nu)_n\}\(s'\|s\)=\\sum_a(?:\\\1_n\(a\|s\)P\(s'\|s,a\)"
            r"|P\(s'\|s,a\)\\\1_n\(a\|s\))(?=[,.;]|$)",
            t.replace(r"^{\prime}", "'").replace(r"^\prime", "'")
        ):
            errors.append("ACTION_MEASURE: Gaussian actions have a density. Integrate mu or pi against P(s'|s,a) over da.")
        if not spec.has_emphatic_trace and re.search(
            r"(?<!not )(?<!never )\b(?:advance|propagate|update) (?:the )?(?:followon )?trace\b",
            re.sub(r"(?<!\\)%[^\n]*", "", text), re.I
        ):
            errors.append("INACTIVE_TRACE: neither multiplier uses the followon trace.")
        if re.search(r"F_\{([^}]*?)([bt])\+1([^}]*)\}=i(?:_n)?\(s_\{\1\2\3\}\)\+\\gamma\\rho", t):
            errors.append("TRACE_NEXT: F at b+1 uses interest of the successor state s', not s_b.")
        if "exact" in (spec.kc, spec.ka):
            # A discounted visit count d is also valid if f* includes the
            # normalizer. Check that the factor occurs exactly once in f*.
            occupancy = r"d_\{\\pi_n,\\gamma\}(?:\^\\top|\(s\))?"
            start = occupancy + r"=\[?"
            kernel = r"\[?p_0(?:\^\\top)?(?:\+\\gamma|\(I-\\gammaP_\{\\pi_n\})"
            ratio = r"f_n\^(?:\*|\{\*\})(?:\(s\))?="
            factor = r"\(1-\\gamma\)"
            raw = re.search(start + kernel, t)
            scaled = re.search(start + factor + kernel, t)
            raw_ratio = re.search(ratio + r"(?:\\frac\{)?" + occupancy + r"(?:/|\}\{)q_\{\\mu_n\}", t)
            scaled_ratio = re.search(ratio + r"(?:\\frac\{)?" + factor + r"(?:\\frac\{)?" + occupancy, t)
            if (raw and raw_ratio) or (scaled and scaled_ratio):
                errors.append("OCCUPANCY: f* must contain the factor (1-gamma) exactly once, in d or in f*.")
        if re.search(
            r"\(I-\\gammaP_\{\\mu_n\}\^\\top\)q_\{\\mu_n\}=\(1-\\gamma\)p_0"
            r"|q_\{\\mu_n\}(?:\^\\top|\(s\))?=\[?(?:\(1-\\gamma\))?\[?(?:p_0(?:\^\\top)?)?"
            r"\(I-\\gammaP_\{\\mu_n\}(?:\^\\top)?\)\^\{-1\}", t
        ):
            errors.append("BEHAVIOR_LAW: q_mu is stationary, P_mu^T q_mu=q_mu. The discounted resolvent belongs to d_pi,gamma.")
        if spec.sampling in ("M", "T"):
            # An action-conditioned P_mu(s'|s,a) may just reflect a notation
            # choice. Reject the explicit product only for an action-free kernel.
            marginal = r"P_\{\\mu_n\}\(s[^)]*\|s(?:_\{[^}]+\}|_[bt])?\)"
            policy = r"\\mu_n\(a[^)]*\|s(?:_\{[^}]+\}|_[bt])?\)"
            adjacent = re.search(marginal + policy + "|" + policy + marginal, t)
            doubled = (r"P_n^{bridge}=" in t and r"=P_n^{bridge}\prod" in t
                       and re.search(r"P_n\^\{bridge\}=[^;]*\\prod[^;]*P_\{\\mu_n\}\(", t)
                       and re.search(r"=P_n\^\{bridge\}\\prod[^;]*\\mu_n\(a[^)]*\)P\(s", t))
            if adjacent or doubled:
                errors.append("JOINT_PATH: use mu(a|s) P(s'|s,a) once in the joint path. P_mu is the action-marginal transition.")
        if stage in ("Micro", "Step01"):
            for force in re.findall(r"[GSF]_\{\\pi,n(?:,b)?\}=([^;]+)", t):
                if re.search(r"\\rho_\{n,b\}\\Delta_\{n,b\}(?:\\frac\{)?\\psi\(", force) and not re.search(r"R_|\\tau|a_\{n,b\}-m_", force):
                    errors.append("ACTOR_SCORE: the explicit actor force is missing (a-m_pi)/sigma_pi^2.")
        if stage == "Step06" and spec.behavior == "D":
            if (re.search(r"A_z\(s\)=\\sum_pJ_p", t)
                    and re.search(r"\\sum_\{z,p,s,t\}K_z\(s,t\)A_z\(s\)\^\\topA_z\(t\)", t)):
                errors.append("PATH_SPLIT: A_z already sums over p. Use only z,s,t outside A_z(s)^T A_z(t).")
            if re.search(r"S_\{AC\}=[^;]*\\Lambda_(?:Q|\{Q,[^}]+\}):D", t):
                errors.append("PATH_SPLIT: use Q:D in S_AC and leave Lambda_Q independent of Q.")
            if re.search(r"S_\{AC\}=-B[^;=]*\\Lambda_([HU])(?:\^\{\(z\)\})?[:,]\1(?![a-zA-Z])", t):
                errors.append("PATH_SPLIT: pair Lambda_H and Lambda_U with microscopic h,u in S_AC. "
                              "Enforce H=h and U=u only after independent variation.")
            if (re.search(r"u_\{(?:z,)?ia\}=\\(?:wide)?hat(?:\{X\}|X)_a\^\\topX_i", t)
                    and re.search(r"U(?:_z)?:C_[^;]*\^\{\\beta\\alpha", t)):
                errors.append("PATH_SPLIT: U:C^{beta alpha} uses u_{ai} with the dual index first. "
                              "Transpose U if the dual index comes second.")
            # A same-sample w/pi moment need not vanish. It cannot stand in
            # for a cross-role Gram contraction of independent feature fields.
            if ("Q_{tot" in t and re.search(r"Q_\{tot[^}]*\}=[^;]*\+2\(?Q_\{w\\pi", t)
                    and re.search(r"S_\{(?:pair|GA)\}[^;]*\+[^;]*Q_\{tot", t)):
                errors.append("PATH_SPLIT: keep the full two-index Gram contraction per feature role. "
                              "Do not add 2Q_wpi to the feature action.")
        if stage == "Step07" and spec.behavior == "D":
            for table, row, width in (("Phi", "phi", "N"), ("Psi", "psi", "M")):
                scaled_row = (rf"\\{table}_(?:s|\{{s,:\}})=\\frac\{{\\{row}\(s\)\^\\top\}}"
                              rf"\{{\\sqrt\{{?{width}\}}?\}}")
                scaled_gram = (rf"K_(?:\\{row}|\{{\\{row}\}})=\\frac\{{1\}}\{{{width}\}}"
                               rf"\\{table}\\{table}\^\\top")
                if re.search(scaled_row, t) and re.search(scaled_gram, t):
                    errors.append(f"GRAM_WIDTH: {table} rows already include 1/sqrt({width}). "
                                  f"Use their unscaled Gram or define raw {table} rows.")
            if re.search(r"\\dim(?:span\(|(?:span)?\\\{)c_\{w,n\},c_\{\\pi,n\},c_\{\\mu,n\}(?:\)|\\\})=3S", t):
                errors.append("CHARGE_DIM: the concatenated charge vector has 3S entries. "
                              "The span of three vectors has dimension at most three.")
            if (re.search(r"w_n=\\sum_sc_\{w,n\}\(s\)\\phi\(s\)(?:[,.;]|$)", t) and r"V_{w,n}=K_\phic_{w,n}" in t
                    and re.search(r"V_\{w,n\}\(s\)=\\frac\{w_n\^\\top\\phi\(s\)\}\{\\sqrt\{?N", t)):
                errors.append("GRAM_WIDTH: for the normalized Gram K_phi, divide the charge expansion "
                              "of w_n by sqrt(N) when V_w=K_phi c_w.")
            if re.search(r"U_\{[^}]*\}\^(?:\*|\{\*\})=E[^;=]*[\[(]F_[^;=]*h_[^;=]*[\])]=0", t):
                errors.append("CAUSAL_PAIR: causality applies to a response and a pre-update field. "
                              "It does not zero a force-field moment.")
        if stage == "Step10" and spec.behavior == "D":
            errors.extend(_evolution(t))
        if stage == "Step11" and spec.has_emphatic_trace:
            # A width factor belongs to the covariance of sqrt(N) fluctuations.
            # It cannot silently enter the Gram comparison of the raw charges.
            if (re.search(r"P_\{n\+1\}(?:\^\{macro\})?=N\[M_\{n\+1\}", t)
                    and not (re.search(r"\\sqrt(?:\{N\}|N)(?:\(|\[)", t)
                             and re.search(r"P_\{n\+1\}(?:\^\{macro\})?/N|\\frac\{P_\{n\+1\}(?:\^\{macro\})?\}\{N\}", t))):
                errors.append("NGQ_WIDTH: define the scaled fluctuations and recover the unscaled "
                              "charge covariance P/N for the physical Gram comparison.")
            if re.search(r"(?<![A-Za-z_])Q=R(?![A-Za-z_^])", t):
                errors.append("NGQ_SIZE: Q is a quadrature count independent of R. GPU Q=max(25600,Q_requested).")
            if re.search(r"1-(?:\\frac\{\\ln2\}\{Q\}|\\ln2/Q)", t):
                errors.append("NGQ_QUANTILE: the tail probability uses log(2)/R, not log(2)/Q.")
    return [f"[{stage}/{language}] {msg}" for msg in errors]


@lru_cache(maxsize=1)
def _catalog() -> ConfigCatalog:
    return ConfigCatalog(_REPO / "data" / "linear_v_1584_configurations.tsv")


def _audit_implementation(spec: RLConfigSpec, src: str, macro: bool, *, approved: bool = False) -> list[str]:
    """Read constants and locked functions statically, without importing generated code."""
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return [f"Invalid Python at line {exc.lineno}"]
    expected = {"CONFIG_ID": spec.config_id}
    for key in ("objective", "solver", "behavior", "sampling", "kc", "ka"):
        expected[key.upper()+"_MODE"] = getattr(spec, key)
    if macro:
        expected["DMFT_ROUTE"] = spec.dmft_route
    errors = []
    for name, value in expected.items():
        assignments = [n.value for n in tree.body if isinstance(n, ast.Assign)
                       and any(isinstance(a, ast.Name) and a.id == name for a in n.targets)]
        if len(assignments) != 1 or not isinstance(assignments[0], ast.Constant) or assignments[0].value != value:
            errors.append(f"OPERATOR: expected one literal binding {name}={value!r}.")
    if macro and spec.has_emphatic_trace:
        locked_moments = {"_cramer_quenched_functional_moments", "_ngq_row_scale",
                          "_ngq_scaled_norms", "_ngq_scaled_rms"}

        def moments(module: ast.Module) -> list[str]:
            return [ast.dump(n) for n in module.body if isinstance(n, ast.FunctionDef)
                    and n.name in locked_moments]

        locked = _REPO / "src" / "templates" / "locked_macro_dmft_skeleton.py"
        template = locked.read_text(encoding="utf-8")
        reference = moments(ast.parse(template))
        actual = moments(tree)
        if approved and actual != reference:
            # Replay the already approved solver from before the root-weight retry.
            # Every other operation, including the Bessel correction, must match.
            previous = re.sub(r"(?ms)^    # BEGIN_ROOT_WEIGHT_RETRY\n.*?^    # END_ROOT_WEIGHT_RETRY\n", "", template)
            reference = moments(ast.parse(previous))
        if len(reference) != len(locked_moments) or actual != reference:
            errors.append("NGQ_MOMENTS: use the locked critic K_phi norm and Bessel weights without particle shrinkage.")
    return errors


def audit_alignment(config_id: str, root: Path) -> list[str]:
    """Audit the candidate tree immediately before GPU dispatch, including resumed jobs."""
    spec = _catalog().get(config_id)
    root = Path(root)
    micro = root / "01_microscopic_equations" / f"{spec.config_id}_microscopic_equations"
    math = root / "02_math_and_wolfram"
    proofs = root / "03_formal_verification"
    compute = root / "04_compute_and_curves"
    errors = []

    def read(path: Path) -> str:
        try:
            # Universal-newline conversion would silently turn an escaped
            # carriage return in a corrupted TeX command into a legal LF.
            src = path.read_bytes().decode("utf-8").strip(" \n")
        except (OSError, UnicodeError):
            src = ""
        if not src:
            errors.append(f"Missing, unreadable or empty {path.relative_to(root)}")
        return src

    def record(path: Path) -> dict:
        try:
            data = json.loads(read(path))
            if isinstance(data, dict):
                return data
        except ValueError:
            pass
        errors.append(f"Invalid object in {path.name}")
        return {}

    meta = record(micro.with_suffix(".json"))
    errors.extend(audit_micro_symbols(spec, meta.get("new_subscripted_symbols", [])))
    published = read(micro.with_suffix(".tex"))
    eqs = meta.get("equations")
    if (meta.get("config_id") != spec.config_id or meta.get("dmft_route") != spec.dmft_route
            or meta.get("active_sectors") != list(spec.active_sectors)
            or not isinstance(eqs, list) or len(eqs) != spec.expected_micro_eq_count):
        errors.append("Micro metadata differs from catalog.")
    elif any(not isinstance(e, dict) or e.get("eq_id") != f"M{i}" or not isinstance(e.get("latex"), str)
             for i, e in enumerate(eqs, 1)):
        errors.append("Invalid microscopic equation labels or content.")
    else:
        # Preserve token boundaries, including TeX command boundaries, in this comparison.
        body = "\n\n".join(e["latex"] for e in eqs)
        lines = "\n".join(row for row in published.splitlines() if not row.startswith("%"))
        if lines.strip() != body.strip():
            errors.append("Micro JSON and TeX equations disagree.")
    errors.extend(audit_text(spec, "Micro", published))

    stages = [f"Step{i:02d}" for i in range(1, spec.num_dmft_steps+1)]
    previous = ""
    for i, stage in enumerate(stages, 1):
        data = record(math / f"{stage}_verified.json")
        errors.extend(audit_text(spec, stage, str(data.get("derivation_chain_summary", "")), "summary"))
        if data.get("step_index") != i or data.get("step_code") != stage:
            errors.append(f"{stage} checkpoint identity mismatch.")
        for language, suffix, key in (("tex", "conclusion.tex", "conclusion_latex"),
                                      ("wls", "derivation.wls", "wls_script")):
            src = read(math / f"{stage}_{suffix}")
            if src != str(data.get(key, "")).strip():
                errors.append(f"{stage} checkpoint and {suffix} disagree.")
            errors.extend(audit_text(spec, stage, src, language))
            if language == "tex":
                errors.extend(audit_transition(spec, stage, previous, src))
                previous = src

    from schemas.step_contracts import build_dmft_step_contracts
    contracts = {c.step_code: c for c in build_dmft_step_contracts(spec)}
    for stage in stages + ["MasterChain"]:
        master = stage == "MasterChain"
        stem = f"MasterChain_{spec.config_id}_DMFT" if master else stage
        coq = read(proofs / "coq" / f"{stem}.v")
        lean_dir = proofs / "lean4"
        active = lean_dir / ("ActiveProof.lean" if master else f"ActiveProof/{stem}.lean")
        lean = read(active)
        cached = lean_dir / f"{stem}.lean"
        if (master or cached.exists()) and read(cached) != lean:
            errors.append(f"{stage} Lean and ActiveProof sources disagree.")
        errors.extend(audit_text(spec, stage, coq, "coq"))
        errors.extend(audit_text(spec, stage, lean, "lean"))
        if not master:
            contract = contracts[stage]
            errors.extend(audit_proposition(spec, stage, contract.required_coq_theorem, coq, "coq"))
            errors.extend(audit_proposition(spec, stage, contract.required_lean_theorem, lean, "lean"))

    for filename in ("micro_mc_impl.py", "macro_dmft_impl.py"):
        src = read(compute / filename)
        if src:
            approved = False
            receipt = root / "00_audit" / "execution_approval.json"
            if filename.startswith("macro") and spec.has_emphatic_trace and receipt.is_file():
                approval = record(receipt)
                approved = (approval.get("config_id") == config_id and
                            approval.get("sha256", {}).get(filename) ==
                            hashlib.sha256((compute / filename).read_bytes()).hexdigest())
            errors.extend(f"{filename} {e}" for e in _audit_implementation(
                spec, src, filename.startswith("macro"), approved=approved))
    return errors
