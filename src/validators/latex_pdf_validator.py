r"""
Strict Formula-Slot LaTeX Validator & Local PDF Compiler (`validators/latex_pdf_validator.py`).

Enforces hard publication-grade PDF layout rules:
  1. Locked Formula Slots Only (`SLOT_MICRO_EQS`, `SLOT_STEP_01`..`SLOT_STEP_10/11`), zero free-form prose.
  2. Single-Line-First & Anti-Fragmentation Rule ("Single-line first, two lines only if needed"):
     - Every independent equation that fits on one line MUST be written on one single line;
     - Only equations physically wider than one line may wrap at a main operator (`=`, `+`, `-`) into 2 lines
       (multi-sector block matrices / `cases` may naturally use matrix rows);
     - Gratuitously splitting a single non-matrix equation into >= 3 lines is deterministically rejected.
  3. No vertical overflow or blank pages. Horizontal overflow must be <= 1.0pt.
  4. Dedicated Dual-Core Closing Highlight Box for the final step's two closed evolution equations.
"""
from __future__ import annotations

import re
import shutil
import subprocess
from pathlib import Path
from typing import Dict, List, Tuple

from validators.symbol_validator import SymbolRegistryValidator

MAX_OVERFULL_HBOX_PT = 1.0
OVERFULL_VBOX_RE = re.compile(r"Overfull \\vbox \(([0-9.]+)pt too high\)")
OVERFULL_FRAME_RE = re.compile(r"Package tcolorbox Warning:[^\n]*overfull")

_MATRIX_ENV_RE = re.compile(
    r"\\begin\{(pmatrix|bmatrix|vmatrix|Vmatrix|Bmatrix|cases|dcases|array|substack)\}[\s\S]*?\\end\{\1\}"
)
_RELATIONAL_OR_HEADER_RE = re.compile(
    r"(?:=|\\equiv|\\approx|\\sim|\\propto|\\le\b|\\leq\b|\\ge\b|\\geq\b|<|>|\\to\b|\\mapsto\b|"
    r"\\rightarrow\b|\\Longrightarrow\b|\\Longleftrightarrow\b|\\iff\b|\\implies\b|"
    r"\\in\b|\\notin\b|\\ne(?:q)?\b|\\subset(?:eq)?\b|\\perp\b|"
    r"\\textbf\s*\{|\\text\s*\{\s*\(M\d+\)|\\text\s*\{\s*[A-Za-z][a-zA-Z ]{4,}|"
    r"^\s*\\text\s*\{\s*[A-Za-z]|"
    r"^\s*\\delta(?:\^\{[^{}]*\})?(?:\\!|\\left|\s)*\()"
)


def extract_formula_slots(tex: str) -> List[str]:
    """Read breakable displays as well as the original boxed aligned format."""
    pattern = r"\\begin\{align\*\}(.*?)\\end\{align\*\}|\\\[\s*\\begin\{aligned\}(.*?)\\end\{aligned\}\s*\\\]"
    return [(a or b).strip().replace(r"\\*", r"\\") for a, b in re.findall(pattern, tex, re.DOTALL)]


def _keep_related_rows(body: str) -> str:
    """Keep continuations, core headings and the last few rows together."""
    body = re.sub(r"\n[ \t]*\n+", "\n", body)
    # Flatten a left-aligned multiline micro update into the outer alignment.
    # Keep matrix and cases environments intact.
    body = re.sub(r"\\begin\{aligned\}\s*&((?:(?!\\(?:begin|end)\{)[\s\S])*?)\\end\{aligned\}",
                  lambda m: m[1], body)
    if body.count("&") == 1 and body.startswith(r"&\text{"):
        body = body[1:]
    # A leading alignment tab plus a second one before '=' would introduce
    # a second equation column. Restrict the repair to top-level rows.
    if r"\begin{" not in body:
        body = re.sub(r"^&(?=[^&\n]+&=)", "", body, flags=re.MULTILINE)
        # A long standalone row in an otherwise aligned set can reserve
        # most of the page for the left column in every subsequent equation.
        if "&=" in body and (body.startswith(r"&\text") or r"\text{" in body):
            pieces = body.split(r"\\")
            for i, row in enumerate(pieces):
                if len(row) > 100 and "&" not in row and not row.lstrip().startswith("[") and (
                        body.startswith(r"&\text") or row.lstrip().startswith(r"\text{")):
                    pieces[i] = "&" + row
            body = r"\\".join(pieces)
    if body.startswith(r"\text{(M"):
        rows = body.splitlines()
        for i, row in enumerate(rows):
            if len(row) > 365 and r"\begin{" not in row and r"\\" not in row.rstrip("\\ "):
                cuts = list(re.finditer(r",\s*\\q?quad\b", row))
                if cuts:
                    split = min(cuts, key=lambda m: abs(len(row) / 2 - m.start())).start() + 1
                    rows[i] = row[:split] + r"\\&" + row[split:]
        body = "\n".join(rows)
    # TeX parses a bracketed matrix entry after \\ as an optional row height.
    # Protect indexed entries while preserving deliberate spacing such as \\[2pt].
    body = re.sub(r"(\\\\)(?=\s*\[[^\[\]\n]+\]\s*[_^])", r"\1{}", body)
    ends = []
    depth = 0
    for match in re.finditer(r"\\begin\{|\\end\{|\\\\", body):
        if match[0] == r"\\":
            if not depth:
                ends.append(match.end())
        else:
            depth += 1 if match[0] == r"\begin{" else -1
    for i in reversed(range(len(ends))):
        end = ends[i]
        prior = body[ends[i - 1] if i else 0:end]
        continuation = re.match(r"\s*&\s*(?:\\q?quad\s*)?(?:[=+\-]|\\times\b)", body[end:])
        if re.match(r"\s*&\s*=", prior):
            continuation = None
        if continuation or r"\textbf{(I" in prior or (len(ends) >= 8 and i >= len(ends) - 4):
            if not body.startswith("*", end):
                body = body[:end] + "*" + body[end:]
    return body


def check_pdf_pages(pdf_path: Path) -> Tuple[bool, str]:
    """Reject empty pages, including pages containing just a folio."""
    try:
        if shutil.which("pdftotext"):
            result = subprocess.run(
                ["pdftotext", "-layout", "-enc", "UTF-8", str(pdf_path), "-"],
                capture_output=True, check=True, timeout=30,
            )
            pages = result.stdout.decode("utf-8").removesuffix("\f").split("\f")
        else:
            try:
                from pypdf import PdfReader
            except ImportError:
                from PyPDF2 import PdfReader
            pages = [page.extract_text() or "" for page in PdfReader(str(pdf_path)).pages]
    except Exception as exc:
        return False, f"Cannot inspect PDF pages with pdftotext or pypdf: {exc}"
    blank = [n for n, text in enumerate(pages, 1) if text.strip() in ("", str(n))]
    if not pages or blank:
        return False, f"Empty or page-number-only PDF pages: {blank}"
    return True, f"{len(pages)} nonblank pages"


def _latex_escape_title(text: str) -> str:
    return (
        text.replace("\\", "\\textbackslash{}")
        .replace("_", "\\_")
        .replace("&", "\\&")
        .replace("%", "\\%")
        .replace("#", "\\#")
    )


class LatexPdfSlotValidator:
    def __init__(self, pdflatex_bin: str, symbol_validator: SymbolRegistryValidator):
        self.pdflatex_bin = pdflatex_bin
        self.symbol_validator = symbol_validator

    @staticmethod
    def audit_single_line_first_formatting(slot_key: str, formula: str) -> Tuple[bool, str]:
        """
        Rejects gratuitous >= 3-line fragmentation of a single non-matrix equation.
        """
        matrix_spans: Dict[str, str] = {}

        def _mask_mat(m: re.Match[str]) -> str:
            tok = f"__MAT_BLOCK_{len(matrix_spans)}__"
            matrix_spans[tok] = m.group(0)
            return tok

        masked = _MATRIX_ENV_RE.sub(_mask_mat, formula.strip())
        raw_rows = [r.strip() for r in re.split(r"\\\\(?:\s*\[[^\]]*\])?", masked) if r.strip()]
        if len(raw_rows) <= 2:
            return True, "OK"

        groups: List[List[str]] = []
        for row in raw_rows:
            clean_amp = re.sub(r"^\s*&\s*(?:\\quad|\\qquad|\s)*", "", row)
            if not groups or _RELATIONAL_OR_HEADER_RE.search(clean_amp) is not None:
                groups.append([row])
            else:
                groups[-1].append(row)

        for grp in groups:
            if len(grp) >= 3:
                has_matrix = any("__MAT_BLOCK_" in r for r in grp)
                restored_len = sum(len(r) for r in grp)
                if not has_matrix and restored_len <= 360:
                    preview = " \\\\ ".join(grp)[:180]
                    return (
                        False,
                        f"[{slot_key}] Single-Line-First Layout Violation: single equation ({restored_len} chars) "
                        f"was fragmented across {len(grp)} lines (`{preview}...`)! Write every equation that fits on "
                        "ONE clean single line, and wrap wider equations at most ONCE into TWO lines at `=`, `+`, or `-`.",
                    )
                if not has_matrix and len(grp) >= 4:
                    preview = " \\\\ ".join(grp)[:180]
                    return (
                        False,
                        f"[{slot_key}] Single-Line-First Layout Violation: single non-matrix equation wrapped across "
                        f"{len(grp)} lines (`{preview}...`); maximum allowed wrap for one non-matrix equation is 2 lines!",
                    )
        return True, "OK"

    def validate_slots_and_compile(
        self,
        *,
        config_id: str,
        config_summary_tex: str,
        dmft_route_title: str,
        expected_slots: List[str],
        step_titles: Dict[str, str],
        filled_slots: Dict[str, str],
        output_pdf_dir: Path,
    ) -> Tuple[bool, str, Path]:
        missing = [s for s in expected_slots if s not in filled_slots or not filled_slots[s].strip()]
        if missing:
            return False, f"Missing required formula slot(s): {missing}", Path()

        extra = [s for s in filled_slots if s not in expected_slots]
        if extra:
            return False, f"Unauthorized extra slot(s) outside locked template: {extra}", Path()

        for slot_key in expected_slots:
            formula = filled_slots[slot_key].strip()
            if "\\documentclass" in formula or "\\begin{document}" in formula or "\\section" in formula:
                return False, f"Slot `{slot_key}` must contain ONLY math formula body, not document structure!", Path()
            ok_sym, msg_sym = self.symbol_validator.validate_latex_formula(formula, slot_key)
            if not ok_sym:
                return False, msg_sym, Path()
            ok_fmt, msg_fmt = self.audit_single_line_first_formatting(slot_key, formula)
            if not ok_fmt:
                return False, msg_fmt, Path()

        tex_source = self._render_locked_latex_document(
            config_id=config_id,
            config_summary_tex=config_summary_tex,
            dmft_route_title=dmft_route_title,
            expected_slots=expected_slots,
            step_titles=step_titles,
            filled_slots=filled_slots,
        )

        output_pdf_dir.mkdir(parents=True, exist_ok=True)
        tex_path = output_pdf_dir / f"{config_id}_DMFT_Derivation_Conclusions.tex"
        pdf_path = output_pdf_dir / f"{config_id}_DMFT_Derivation_Conclusions.pdf"
        tex_path.write_text(tex_source, encoding="utf-8")

        last_stdout = ""
        for _ in range(2):
            proc = subprocess.run(
                [
                    self.pdflatex_bin,
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    f"-output-directory={output_pdf_dir}",
                    str(tex_path),
                ],
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=60,
            )
            last_stdout = (proc.stdout or "") + "\n" + (proc.stderr or "")
            if proc.returncode != 0:
                log_excerpt = last_stdout[-2200:]
                return False, f"Local pdflatex compilation failed:\n{log_excerpt}", Path()

        if not pdf_path.exists() or pdf_path.stat().st_size < 1024:
            return False, "pdflatex exited 0 but PDF file was not created properly.", Path()

        log_path = tex_path.with_suffix(".log")
        if log_path.exists():
            last_stdout = log_path.read_text(encoding="utf-8", errors="replace")
        vertical = [float(pt) for pt in OVERFULL_VBOX_RE.findall(last_stdout)]
        if vertical:
            return False, f"Overfull \\vbox ({max(vertical):.3f}pt too high). Split the oversized display between equations.", Path()
        if OVERFULL_FRAME_RE.search(last_stdout):
            return False, "Formula box content exceeds the available page height.", Path()

        tex_lines = tex_source.splitlines()
        overfull_details: List[Tuple[float, str]] = []
        for m in re.finditer(
            r"Overfull \\hbox \(([0-9.]+)pt too wide\) in (?:paragraph|alignment) at lines (\d+)--(\d+)",
            last_stdout,
        ):
            pt = float(m.group(1))
            if pt > MAX_OVERFULL_HBOX_PT:
                l_start = max(1, int(m.group(2)) - 2)
                l_end = min(len(tex_lines), int(m.group(3)) + 1)
                snippet = " | ".join(s.strip() for s in tex_lines[l_start - 1 : l_end] if s.strip())[:240]
                overfull_details.append((pt, f"lines {m.group(2)}--{m.group(3)}: {snippet}"))
        if not overfull_details:
            for m in re.finditer(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", last_stdout):
                pt = float(m.group(1))
                if pt > MAX_OVERFULL_HBOX_PT:
                    ctx = last_stdout[max(0, m.start() - 30) : min(len(last_stdout), m.end() + 160)].strip()
                    overfull_details.append((pt, ctx))

        if overfull_details:
            overfull_details.sort(key=lambda x: x[0], reverse=True)
            top_msgs = "; ".join(f"{pt:.2f}pt ({ctx})" for pt, ctx in overfull_details[:3])
            return (
                False,
                f"Formula line(s) exceeded strict PDF margin threshold <= {MAX_OVERFULL_HBOX_PT:.1f}pt "
                f"({len(overfull_details)} overfull box(es), worst: {top_msgs}). "
                "Place distinct independent `,\\quad` equations on separate single lines (`\\\\`), and wrap any "
                "single equation wider than textwidth ONCE into 2 lines at `=`, `+`, or `-`!",
                Path(),
            )

        ok, page_info = check_pdf_pages(pdf_path)
        if not ok:
            return False, page_info, Path()
        return True, f"Compiled {pdf_path.name} ({page_info}, no vertical overflow, horizontal overflow <= 1.0pt).", pdf_path

    @staticmethod
    def _render_locked_latex_document(
        *,
        config_id: str,
        config_summary_tex: str,
        dmft_route_title: str,
        expected_slots: List[str],
        step_titles: Dict[str, str],
        filled_slots: Dict[str, str],
    ) -> str:
        safe_route = _latex_escape_title(dmft_route_title)
        blocks: List[str] = []
        final_slot = expected_slots[-1] if expected_slots else ""
        for slot_key in expected_slots:
            title = _latex_escape_title(step_titles[slot_key])
            math_body = _keep_related_rows(filled_slots[slot_key].strip())
            style = "derivation"
            if slot_key == final_slot:
                style += ",dualcore"
            blocks.append(
                f"\\begin{{tcolorbox}}[{style},title={{{title}}},\n"
                f"  title after break={{{title} (continued)}}]\n"
                "\\begin{align*}\n"
                f"{math_body}\n"
                "\\end{align*}\n"
                "\\end{tcolorbox}\n"
            )

        joined_blocks = "\n".join(blocks)
        return (
            "\\documentclass[10pt]{article}\n"
            "\\usepackage[a4paper,landscape,top=10mm,bottom=14mm,footskip=22pt,left=10mm,right=10mm]{geometry}\n"
            "\\usepackage{amsmath,amssymb,mathtools,bm}\n"
            "\\usepackage{tcolorbox}\n"
            "\\tcbuselibrary{breakable}\n"
            "\\definecolor{ink}{HTML}{223A50}\n"
            "\\tcbset{derivation/.style={breakable,sharp corners,lines before break=9,\n"
            "  boxrule=0.4pt,boxsep=0pt,left=5pt,right=5pt,top=5pt,bottom=5pt,\n"
            "  toptitle=4pt,bottomtitle=4pt,before skip=7pt,after skip=7pt,\n"
            "  colframe=ink!50,colback=white,colbacktitle=ink!8,coltitle=ink,\n"
            "  fonttitle=\\bfseries,fontupper=\\footnotesize,\n"
            "  before upper={\\allowdisplaybreaks[2]\\setlength{\\abovedisplayskip}{1pt}\n"
            "    \\setlength{\\belowdisplayskip}{1pt}}},\n"
            "  dualcore/.style={boxrule=1.1pt,colframe=ink,colbacktitle=ink,coltitle=white}}\n"
            "\\setlength{\\parindent}{0pt}\n"
            "\\raggedbottom\n"
            "\\pagestyle{plain}\n"
            "\\newcommand{\\E}{\\mathbb{E}}\n"
            "\\newcommand{\\Cov}{\\operatorname{Cov}}\n"
            "\\newcommand{\\Var}{\\operatorname{Var}}\n"
            "\\newcommand{\\tr}{\\operatorname{tr}}\n"
            "\\newcommand{\\dd}{\\mathrm{d}}\n"
            "\\newcommand{\\sgn}{\\operatorname{sgn}}\n"
            "\\begin{document}\n"
            "\\begin{center}\n"
            f"  {{\\large\\textbf{{{config_id}: Certified Step-by-Step DMFT Derivation \\& Closed Dual Core Equations}}}}\\\\[2pt]\n"
            f"  {{\\footnotesize \\textrm{{{safe_route}}} $\\;\\cdot\\; {config_summary_tex}$}}\n"
            "\\end{center}\n"
            "\\vspace{3pt}\n"
            f"{joined_blocks}\n"
            "\\end{document}\n"
        )


def audit_single_line_first_formatting(formula: str, slot_key: str = "SLOT") -> Tuple[bool, str]:
    return LatexPdfSlotValidator.audit_single_line_first_formatting(slot_key, formula)


LatexFormulaSlotPDFValidator = LatexPdfSlotValidator
