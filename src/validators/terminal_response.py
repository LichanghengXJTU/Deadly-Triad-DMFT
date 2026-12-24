"""Endpoint checks for compact TeX. State sources may include the last state."""

from __future__ import annotations

import re


_RANGE = ("RESPONSE_RANGE: keep the state and source through L, but index update "
          "responses only from 0 to L-1. If a common array is needed, explicitly "
          "zero-pad its terminal response without adding a Fourier variable.")


def _normalize(t: str) -> str:
    return (t.replace(r"\widehat", r"\hat").replace(r"\hat{X}", r"\hatX")
            .replace(r"\mathcalI", "I").replace(r"\mathcalP", "P")
            .replace(r"\leq", r"\le").replace(r"\ldots", r"\dots")
            .replace(r"\cdots", r"\dots").replace(r"\{", "[").replace(r"\}", "]"))


def _padded(t: str) -> bool:
    return bool(re.search(
        r"\\hatX(?:\^[a-z])?_(?:L|\{\(?[^;={}()]+,L\)?\})(?:\^[a-z])?"
        r"(?:=|\\equiv)(?:\\mathbf\{?0\}?|0)(?=[,;.]|\\text|$)", t))


def _full_response_domain(t: str) -> bool:
    """Check only explicit declarations involving the response index."""
    if r"\hatX_a" not in t:
        return False
    full = r"\[0,\\dots,L\]"
    # The same product set declared for state and response indices.
    roles = r"\[[^\[\];]*\]\\times" + full
    if re.search(r"(?:i,a,j,c|i,j,a,c|a,c)\\in(?:I=)?" + roles, t):
        return True
    if re.search("I=" + roles + r"[,;]*(?:i,j,)?a,c\\inI(?=[,;.]|$)", t):
        return True
    # Separate role sets with an explicit sum over the full response domain.
    if (re.search(r"I_\\phi=\[\(w,m\)(?::0\\lem\\leL\]|\]_\{m=0\}\^L)", t)
            and r"\sum_{a\inI_z}" in t):
        return True
    if re.search(r"a=\([^,;]+,m'\)[^.]{0,80}m,m'\\in" + full, t):
        return True
    # Explicit shared clock for the embedded components of both vectors.
    return (r"\ell\in[0,\dots,L]" in t and r"\hatX_{(w,\ell)}=" in t
            and not re.search(r"\\ell(?:<L|\\leL-1|\\in\[0,\\dots,L-1\])", t))


def response_error(stage: str, current: str, previous: str = "") -> str | None:
    """Use Step06 alongside Step05 so an explicit padding convention survives."""
    t = _normalize(current)
    if stage == "Step01":
        # Require a declaration of the vector itself, not a measure named 0:L.
        if (re.search(r"\\hatX_n(?:\^\{act\})?=\([^();]*\)[,;]*n=0,\\dots,L(?=[,;.]|$)", t)
                and r"\sum_{n=0}^{L-1}" in t and r"\sum_{n=0}^L" in t and not _padded(t)):
            return _RANGE
    elif stage == "Step06":
        prev = _normalize(previous)
        if not (_padded(prev) or _padded(t)) and (_full_response_domain(prev) or _full_response_domain(t)):
            return _RANGE
    elif stage == "Step07":
        # Do not flag blocks explicitly restricted to pre-update states.
        if (re.search(r"0\\lem\\leL[,;][^.]{0,80}i,j\\inI=\[[^\]]+\]\\times\[0,\\dots,L-1\]", t)
                and r"a,c\inI_-" in t and r"i\inI}" in t):
            return ("STATE_RANGE: the declared state index m reaches L but the "
                    "same state sum ends at L-1. Separate the state domain from "
                    "the update domain or explicitly restrict the block.")
    return None
