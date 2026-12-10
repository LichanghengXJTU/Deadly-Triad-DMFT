r"""
Strict Formula-Slot LaTeX Validator & Local PDF Compiler.

Enforces the user's PDF formatting rule:
  - The PDF contains ONLY the strictly formatted step-by-step DMFT derivation conclusions
    (Microscopic starting system + Step 1 .. Step 10/11 conclusions + final closed macroscopic
    dynamical & noise matrix evolution equations).
  - The AI agent ONLY fills locked formula slots (`SLOT_MICRO_EQS`, `SLOT_STEP_01`, ...,
    `SLOT_STEP_XX`). Free-form narrative prose outside math mode is forbidden.
  - All formula slots are audited against `SymbolRegistryValidator` and compiled locally
    via `pdflatex` to produce `<CONFIG_ID>_DMFT_Derivation_Conclusions.pdf`.
"""
from __future__ import annotations

import re
import subprocess
from pathlib import Path
from typing import Dict, List, Tuple

from validators.symbol_validator import SymbolRegistryValidator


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

        tex_lines = tex_source.splitlines()
        overfull_details: List[Tuple[float, str]] = []
        for m in re.finditer(r"Overfull \\hbox \(([0-9.]+)pt too wide\) in (?:paragraph|alignment) at lines (\d+)--(\d+)", last_stdout):
            pt = float(m.group(1))
            if pt > 25.0:
                l_start = max(1, int(m.group(2)) - 2)
                l_end = min(len(tex_lines), int(m.group(3)) + 1)
                snippet = " | ".join(s.strip() for s in tex_lines[l_start - 1 : l_end] if s.strip())[:240]
                overfull_details.append((pt, f"lines {m.group(2)}--{m.group(3)}: {snippet}"))
        if not overfull_details:
            for m in re.finditer(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", last_stdout):
                pt = float(m.group(1))
                if pt > 25.0:
                    ctx = last_stdout[max(0, m.start() - 30) : min(len(last_stdout), m.end() + 160)].strip()
                    overfull_details.append((pt, ctx))

        if overfull_details:
            overfull_details.sort(key=lambda x: x[0], reverse=True)
            top_msgs = "; ".join(f"{pt:.1f}pt ({ctx})" for pt, ctx in overfull_details[:3])
            return (
                False,
                f"Formula line(s) exceeded PDF page margin ({len(overfull_details)} overfull box(es), worst: {top_msgs}). "
                "Split every long `,\\quad` chain or multi-term equation across multiple aligned lines using `\\\\ &` or `\\\\ &=` "
                "(keep each individual aligned line <= 165 LaTeX characters) so all formulas fit cleanly inside the landscape A4 box!",
                Path(),
            )

        return True, f"Compiled {pdf_path.name} ({pdf_path.stat().st_size} bytes) cleanly.", pdf_path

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
        for slot_key in expected_slots:
            title = _latex_escape_title(step_titles[slot_key])
            math_body = filled_slots[slot_key].strip()
            block = (
                "\\noindent\\begin{minipage}{\\textwidth}\n"
                f"\\noindent\\textbf{{{title}}}\\\\[2pt]\n"
                "\\setlength{\\fboxsep}{5pt}\n"
                "\\noindent\\fbox{\\begin{minipage}{\\dimexpr\\textwidth-2\\fboxsep-2\\fboxrule\\relax}\n"
                "\\scriptsize\n"
                "\\[\n"
                "\\begin{aligned}\n"
                f"{math_body}\n"
                "\\end{aligned}\n"
                "\\]\n"
                "\\end{minipage}}\n"
                "\\end{minipage}\n"
                "\\vspace{5pt}\n"
            )
            blocks.append(block)

        joined_blocks = "\n".join(blocks)
        return (
            "\\documentclass[10pt]{article}\n"
            "\\usepackage[a4paper,landscape,top=10mm,bottom=12mm,left=10mm,right=10mm]{geometry}\n"
            "\\usepackage{amsmath,amssymb,mathtools,bm}\n"
            "\\setlength{\\parindent}{0pt}\n"
            "\\allowdisplaybreaks[4]\n"
            "\\pagestyle{plain}\n"
            "\\newcommand{\\E}{\\mathbb{E}}\n"
            "\\newcommand{\\Cov}{\\operatorname{Cov}}\n"
            "\\newcommand{\\Var}{\\operatorname{Var}}\n"
            "\\newcommand{\\tr}{\\operatorname{tr}}\n"
            "\\newcommand{\\dd}{\\mathrm{d}}\n"
            "\\newcommand{\\sgn}{\\operatorname{sgn}}\n"
            "\\begin{document}\n"
            "\\begin{center}\n"
            f"  {{\\large\\textbf{{{config_id}: Certified Step-by-Step DMFT Derivation Conclusions}}}}\\\\[2pt]\n"
            f"  {{\\footnotesize \\textrm{{{safe_route}}} $\\;\\cdot\\; {config_summary_tex}$}}\n"
            "\\end{center}\n"
            "\\vspace{3pt}\n"
            f"{joined_blocks}\n"
            "\\end{document}\n"
        )
