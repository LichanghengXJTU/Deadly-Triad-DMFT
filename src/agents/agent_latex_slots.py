r"""
Stage 5 — Strict Formula-Slot LaTeX PDF Agent (`LatexPdfSlotAgent`):
Fills ONLY the locked formula slots (`SLOT_MICRO_EQS`, `SLOT_STEP_01`..`SLOT_STEP_10/11`)
containing every step and ONLY every step's certified DMFT derivation conclusion,
audited against `SymbolRegistryValidator`, `DMFTStructuralValidator`, and compiled locally
to PDF via `pdflatex`.
"""
from __future__ import annotations

import json
import re
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from core.config_catalog import RLConfigSpec
from core.stateless_agent import StatelessAgentEngine
from schemas.step_contracts import (
    build_config_summary_tex,
    format_micro_equations_slot_latex,
)
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.latex_pdf_validator import LatexPdfSlotValidator


SYSTEM_PROMPT_LATEX_SLOTS = r"""You are Agent_LatexPdfSlotFiller, an isolated formula-slot assembly agent in a tightly constrained DMFT workflow.
You have ZERO shared memory with any other agent.
Your sole task is to format and fill the locked LaTeX formula slots for the final step-by-step DMFT derivation conclusions PDF, outputting strict JSON:
{
  "config_id": "Vxxxx",
  "slots": {
    "SLOT_MICRO_EQS": "<aligned LaTeX math lines for initial microscopic equations>",
    "SLOT_STEP_01": "<aligned LaTeX math conclusion for Step 1>",
    ...
  }
}
HARD GATEKEEPER CONSTRAINTS (ANY VIOLATION TRIGGERS IMMEDIATE REJECTION):
1. Write EVERY step and ONLY every step's certified DMFT derivation conclusion from `certified_step_formulas` into its exact slot key (`expected_slots`), preserving ALL active parameter sectors (`w, \\theta^\\pi, \\theta^\\mu`, plus `y` / `\\eta` when active), dynamic multipliers (`f^*`, `k_0`, `F_{n,b}`, `f_{\\eta,n}`), Markov bridge / total covariance structure, and Master Symbol Registry compliance.
2. NEVER include `\\documentclass`, `\\section`, `\\begin{document}`, `\\begin{aligned}`, `\\[`, `$`, or narrative prose paragraphs — the landscape A4 template wraps each slot in a page-breakable `align*` display.
3. Every symbol and command MUST belong to `allowed_base_identifiers` and `allowed_latex_commands` (NEVER introduce unregistered macros like `\\C`, `\\R`, `\\N`, `\\abs`, `\\norm`, `\\diag`, and always wrap multi-letter descriptive words in `\\mathrm{...}` or `\\text{...}`).
4. STRICT SINGLE-LINE-FIRST LAYOUT & ZERO-OVERFLOW RULE (`Overfull \\hbox <= 1.0pt`):
   - SINGLE-LINE-FIRST RULE ("Single-line first, two lines only if needed"): Every independent equation that fits within landscape A4 box width (`<= 185` LaTeX characters) MUST be written on ONE clean single line!
   - If multiple independent equations are joined by `,\\quad` and exceed ~185 characters combined, place each independent equation on its OWN single aligned line (`\\\\`), one equation per line!
   - ONLY when a SINGLE equation is physically wider than one line (`> 185` LaTeX characters) may you wrap that equation ONCE into TWO lines at a main binary operator (`=`, `+`, `-`) via `\\\\ &\\quad + ...` (only multi-sector block matrices `\\begin{pmatrix}...\\end{pmatrix}` / `\\begin{bmatrix}...\\end{bmatrix}` or `\\begin{cases}...\\end{cases}` may naturally span matrix rows).
   - NEVER fragment a short or medium single equation across 3+ lines (deterministic anti-fragmentation gatekeeper rejects `>= 3` lines for one non-matrix equation!), and NEVER exceed the margin (`Overfull \\hbox > 1.0pt` is rejected)!
5. Preserve all certified math tokens in order. Only whitespace, alignment, line breaks outside matrices
and delimiter sizing may change. Preserve the actual final equations of the configured route.
"""


def formula_tokens(tex: str) -> list[str]:
    """Ignore display layout only. Matrix rows and columns carry mathematical content."""
    result = []
    depth = 0
    layout = {r"\quad", r"\qquad", r"\,", r"\!", r"\;", r"\:", r"\ ", r"\left", r"\right"}
    for token in re.findall(r"\\[a-zA-Z]+|\\.|[^\s]", tex):
        if token == r"\begin":
            depth += 1
        if token == r"\end":
            depth -= 1
        if token in layout or re.fullmatch(r"\\(?:big|Big|bigg|Bigg)[lr]?", token):
            continue
        if not depth and token in (r"\\", "&"):
            continue
        result.append(token)
    return result


def build_formula_slots(
    spec: RLConfigSpec,
    micro_eqs: List[Dict[str, str]],
    math_results: List[Dict[str, Any]],
) -> Tuple[List[str], Dict[str, str], Dict[str, str], str]:
    """Assemble the same headings and formula sources for live and local builds."""
    micro_slot_tex = format_micro_equations_slot_latex(micro_eqs)
    expected_slots = ["SLOT_MICRO_EQS"] + [r["slot_key"] for r in math_results]

    step_titles: Dict[str, str] = {
        "SLOT_MICRO_EQS": f"Initial Microscopic RL Equation System ({spec.config_id}: {spec.expected_micro_eq_count} Equations, Sectors: {', '.join(spec.active_sectors)})"
    }
    certified_slots: Dict[str, str] = {"SLOT_MICRO_EQS": micro_slot_tex}
    for r in math_results:
        step_titles[r["slot_key"]] = r["title"]
        certified_slots[r["slot_key"]] = r["conclusion_latex"]

    route_title = (
        "10-Step High-Dimensional Gaussian Dynamical Mean-Field Theory (DMFT)"
        if spec.dmft_route == "GAUSSIAN_10_STEP"
        else "11-Step Non-Gaussian Single-Site Functional Annealed/Quenched DMFT (NGQ-DMFT)"
    )
    return expected_slots, step_titles, certified_slots, route_title


def run_latex_pdf_slot_agent(
    *,
    engine: StatelessAgentEngine,
    spec: RLConfigSpec,
    micro_eqs: List[Dict[str, str]],
    math_results: List[Dict[str, Any]],
    latex_validator: LatexPdfSlotValidator,
    structural_validator: Optional[DMFTStructuralValidator] = None,
    output_pdf_dir: Path,
    model: Optional[str] = None,
) -> Dict[str, Any]:
    struct_val = structural_validator or DMFTStructuralValidator()
    expected_slots, step_titles, certified_slots, route_title = build_formula_slots(spec, micro_eqs, math_results)
    config_summary_tex = build_config_summary_tex(spec)

    sym_val = latex_validator.symbol_validator
    input_payload = {
        "config_id": spec.config_id,
        "dmft_route": spec.dmft_route,
        "active_sectors": list(spec.active_sectors),
        "expected_slots": expected_slots,
        "allowed_base_identifiers": sym_val.allowed_roots_list,
        "allowed_latex_commands": sym_val.allowed_cmds_list,
        "authorized_multi_char_tags": sym_val.authorized_tags_list,
        "certified_step_formulas": certified_slots,
    }

    def _validate(parsed: Dict[str, Any]) -> Tuple[bool, str, Optional[Dict[str, Any]]]:
        slots = parsed.get("slots")
        if not isinstance(slots, dict):
            return False, "Output JSON must contain a `slots` dictionary!", None
        clean_slots = {str(k): str(v).strip() for k, v in slots.items()}

        if set(clean_slots) != set(expected_slots):
            return False, "Missing or extra formula slot", None
        for name, source in direct_slots.items():
            if formula_tokens(source) != formula_tokens(clean_slots[name]):
                return False, f"Formatting changed mathematical content in {name}", None
        prev_slot_ltx = ""
        for r in math_results:
            sk = r["slot_key"]
            if sk in clean_slots:
                ok_st, msg_st = struct_val.validate_math_step(
                    spec=spec,
                    step_index=r["step_index"],
                    step_code=r["step_code"],
                    conclusion_latex=clean_slots[sk],
                    prev_step_latex=prev_slot_ltx,
                    derivation_notes=r.get("derivation_chain_summary", "Certified Stage-2 derivation step." * 3),
                )
                if not ok_st:
                    return False, f"PDF slot `{sk}` violated DMFT structural invariant: {msg_st}", None
                prev_slot_ltx = clean_slots[sk]

        ok, msg, pdf_path = latex_validator.validate_slots_and_compile(
            config_id=spec.config_id,
            config_summary_tex=config_summary_tex,
            dmft_route_title=route_title,
            expected_slots=expected_slots,
            step_titles=step_titles,
            filled_slots=clean_slots,
            output_pdf_dir=output_pdf_dir,
        )
        if not ok:
            return False, msg, None
        return (
            True,
            msg,
            {
                "config_id": spec.config_id,
                "slots": clean_slots,
                "pdf_path": str(pdf_path),
                "tex_path": str(pdf_path.with_suffix(".tex")),
            },
        )

    def _format_certified_display(body: str) -> str:
        body = body.strip()
        if body.startswith("$") and body.endswith("$"):
            body = body[1:-1]
        row_end = "\\\\\n"
        body = re.sub(r"\\+n(?=\s*&)", lambda _: row_end, body)
        body = re.sub(r"(?<!\\)\\\n", lambda _: row_end, body)
        body = re.sub(r"\\\\&\n\s*&", lambda _: row_end + "&", body)
        body = re.sub(r"(?<![\\\s])\n(?=\s*&)", lambda _: row_end, body)
        body = re.sub(r"K\^\*(?=_\{[^{}]*\}\^)", r"{K^*}", body)
        rows = re.split(r"(\\\\\s*&)", body)
        for idx_r, row_r in enumerate(rows):
            if len(re.findall(r"\\left\b", row_r)) != len(re.findall(r"\\right\b", row_r)):
                rows[idx_r] = re.sub(r"\\(?:left|right)\b", r"\\Big", row_r)
        return "".join(rows)

    t_direct0 = time.monotonic()
    direct_slots = {k: _format_certified_display(v) for k, v in certified_slots.items()}
    ok_direct, msg_direct, norm_direct = _validate({"config_id": spec.config_id, "slots": direct_slots})
    if ok_direct and norm_direct is not None:
        engine.record_verified_checkpoint_agent(
            agent_id=f"Agent_LatexPdfSlotFiller_{spec.config_id}",
            stage="Stage5_LockedFormulaSlotPDF",
            role="Strict Formula-Slot LaTeX PDF Assembly Agent",
            output_text=json.dumps({"config_id": spec.config_id, "slots": direct_slots}, ensure_ascii=False),
            validator_notes=f"[DIRECT-CERTIFIED-SLOTS] {msg_direct}",
            prompt_tokens=0,
            completion_tokens=0,
            latency_seconds=round(time.monotonic() - t_direct0, 3),
            attempt_count=1,
        )
        return norm_direct

    return engine.invoke_validated_agent(
        agent_id=f"Agent_LatexPdfSlotFiller_{spec.config_id}",
        stage="Stage5_LockedFormulaSlotPDF",
        role="Strict Formula-Slot LaTeX PDF Assembly Agent",
        system_prompt=SYSTEM_PROMPT_LATEX_SLOTS,
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )
