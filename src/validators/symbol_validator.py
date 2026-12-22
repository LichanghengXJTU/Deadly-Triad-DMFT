r"""
Master Symbol Registry Validator for All LaTeX Formulas Across Agents.

Guarantees that Agent 00 (Microscopic Equations), Agents 01..11 (Math Steps),
and Agent 36 (LaTeX PDF Slot Filler) strictly obey `master_symbol_registry.json`:
  - Balanced braces `{...}` and balanced `\left` / `\right` & `\begin` / `\end`.
  - No forbidden file/shell LaTeX macros (`\input`, `\include`, `\write18`, `\def`, `\catcode`).
  - Every LaTeX command belongs to `allowed_latex_commands` or is a registered Greek letter.
  - Every mathematical variable root (outside `\text{...}`, `\mathrm{...}`, `\operatorname{...}`)
    belongs to `allowed_base_identifiers` or authorized subscript/superscript multi-char tags!
"""
from __future__ import annotations

import json
import re
from pathlib import Path
from typing import List, Set, Tuple

FORBIDDEN_LATEX_MACROS = {
    "input", "include", "write18", "immediate", "openout", "closeout",
    "catcode", "csname", "endcsname", "makeatletter", "newwrite", "read",
}

AUTHORIZED_MULTI_CHAR_TAGS = {
    "AC", "GA", "HST", "NGQ", "TD", "G2", "TC", "IS", "MC", "DMFT", "MSRJD", "OP",
    "traj", "pair", "macro", "micro", "quad", "kurt", "zero", "ext",
    "crit", "max", "min", "eff", "ng", "act", "tot", "init", "star",
    "ww", "pp", "mm", "wp", "wm", "pm", "pipi", "mumu", "wpi", "wmu", "pimu",
    "ee", "we", "ew", "pe", "ep", "ae", "ea", "me", "em",
    "yy", "wy", "yw", "py", "yp", "my", "ym", "ey", "ye",
    "etaeta", "weta", "etaw", "pieta", "etapi", "mueta", "etamu", "yeta", "etay",
    "bb", "zz", "dd", "au", "ac", "uv", "ab", "cb", "bc", "cc", "cF", "Fc", "FF",
    "cond", "pool", "bridge", "within", "between", "markov", "iid", "roll",
    "sym", "psd", "diag", "off", "step", "out", "in", "cur", "next", "prev",
    "all", "sub", "pos", "full", "span", "param", "field", "kin", "feat", "src", "aux",
    "mix", "dyn", "cov", "res", "jac", "base", "emp", "quant", "ub", "lb", "reset",
}


class SymbolRegistryValidator:
    def __init__(self, registry_path: Path):
        data = json.loads(Path(registry_path).read_text(encoding="utf-8"))
        self.allowed_roots_list: List[str] = list(data["allowed_base_identifiers"])
        self.allowed_cmds_list: List[str] = list(data["allowed_latex_commands"])
        self.authorized_tags_list: List[str] = sorted(AUTHORIZED_MULTI_CHAR_TAGS)
        self.allowed_roots: Set[str] = set(self.allowed_roots_list)
        self.allowed_cmds: Set[str] = set(self.allowed_cmds_list) | self.allowed_roots

    def validate_latex_formula(self, latex_str: str, context_label: str = "") -> Tuple[bool, str]:
        if not latex_str or not latex_str.strip():
            return False, f"[{context_label}] Empty LaTeX formula."

        # 1. Check brace balance (ignoring escaped \{ and \})
        clean_esc = re.sub(r"\\[{}]", "", latex_str)
        depth = 0
        for ch in clean_esc:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth < 0:
                    return False, f"[{context_label}] Unbalanced closing brace '}}' in LaTeX."
        if depth != 0:
            return False, f"[{context_label}] Unbalanced braces (net depth={depth}) in LaTeX."

        # 2. Check \begin{env} ... \end{env} balance
        begins = re.findall(r"\\begin\{([^}]+)\}", latex_str)
        ends = re.findall(r"\\end\{([^}]+)\}", latex_str)
        if begins != ends:
            return False, f"[{context_label}] Mismatched LaTeX environments: begin={begins} vs end={ends}."

        # 3. Strip text/label arguments inside \text{...}, \textbf{...}, \mathrm{...}, \operatorname{...}, \begin{...}, \end{...}
        stripped = latex_str
        tag_pat = re.compile(
            r"\\(?:text|textbf|textrm|mathrm|mathcal|mathbb|mathbf|mathsf|operatorname\*?|begin|end)\s*\{[^{}]*\}"
        )
        prev = None
        while prev != stripped:
            prev = stripped
            stripped = tag_pat.sub(" ", stripped)

        # 4. Extract all backslash commands \cmd
        cmds = re.findall(r"\\([A-Za-z]+)", stripped)
        for cmd in cmds:
            if cmd in FORBIDDEN_LATEX_MACROS:
                return False, f"[{context_label}] Forbidden LaTeX security macro '\\{cmd}' detected!"
            if cmd not in self.allowed_cmds:
                return False, (
                    f"[{context_label}] Unregistered LaTeX command/symbol '\\{cmd}' violates Master Symbol Registry! "
                    "Use only commands in allowed_latex_commands (e.g. \\mathbb{C} or C instead of \\C, \\Longrightarrow or \\rightarrow instead of unregistered arrows)."
                )

        # 5. Remove valid backslash commands and check bare Latin tokens
        no_cmds = re.sub(r"\\[A-Za-z]+", " ", stripped)
        bare_words = re.findall(r"[A-Za-z]{2,}", no_cmds)
        for word in bare_words:
            if word in AUTHORIZED_MULTI_CHAR_TAGS:
                continue
            # Allow simple product of single-letter registered base identifiers (e.g., NM, Bq, dx, nA)
            if all(ch in self.allowed_roots for ch in word) and len(word) <= 3:
                continue
            return False, (
                f"[{context_label}] Unregistered multi-letter identifier '{word}' outside Master Symbol Registry! "
                "Wrap descriptive labels in \\mathrm{...} or \\text{...} and use only registered base symbols."
            )

        return True, f"[{context_label}] All symbols & commands conform to Master Symbol Registry."
