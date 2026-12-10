r"""
Stage 5 — Strict Formula-Slot LaTeX PDF Agent (`LatexPdfSlotAgent`):
Fills ONLY the locked formula slots (`SLOT_MICRO_EQS`, `SLOT_STEP_01`..`SLOT_STEP_10/11`)
containing every step and ONLY every step's certified DMFT derivation conclusion,
audited against `SymbolRegistryValidator`, `DMFTStructuralValidator`, and compiled locally
to PDF via `pdflatex`.
"""
from __future__ import annotations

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
2. NEVER include `\\documentclass`, `\\section`, `\\begin{document}`, `\\begin{aligned}`, `\\[`, `$`, or narrative prose paragraphs — each slot is placed directly inside `\\[ \\begin{aligned} <SLOT> \\end{aligned} \\]` in a locked landscape A4 LaTeX template and compiled locally by `pdflatex`.
3. Every symbol and command MUST belong to `allowed_base_identifiers` and `allowed_latex_commands` (NEVER introduce unregistered macros like `\\C`, `\\R`, `\\N`, `\\abs`, `\\norm`, `\\diag`, and always wrap multi-letter descriptive words in `\\mathrm{...}` or `\\text{...}`).
4. STRICT MARGIN & LINE-WRAPPING RULE (`Overfull \\hbox <= 25pt`):
   - NEVER put 3+ `,\\quad`-separated equations on one single line!
   - Split every long equation or `,\\quad` chain across 3 to 6 aligned lines using `\\\\ &` or `\\\\ &=` (keeping EVERY individual line between `\\\\` breaks under ~160 LaTeX characters, and replacing any wide single-line `\\begin{array}{l}...\\end{array}` with clean `\\\\ &` aligned lines) so `pdflatex` compiles with ZERO overfull boxes > 25pt!
"""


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
    config_summary_tex = build_config_summary_tex(spec)
    final_slot_key = math_results[-1]["slot_key"]
    final_step_idx = math_results[-1]["step_index"]
    final_step_code = math_results[-1]["step_code"]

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

        if final_slot_key in clean_slots:
            ok_fin, msg_fin = struct_val.validate_final_macro_equations(
                spec=spec,
                step_index=final_step_idx,
                step_code=final_step_code,
                conclusion_latex=clean_slots[final_slot_key],
            )
            if not ok_fin:
                return False, f"Final PDF slot `{final_slot_key}` lost required formal macroscopic structure: {msg_fin}", None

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

    return engine.invoke_validated_agent(
        agent_id=f"Agent_LatexPdfSlotFiller_{spec.config_id}",
        stage="Stage5_LockedFormulaSlotPDF",
        role="Strict Formula-Slot LaTeX PDF Assembly Agent",
        system_prompt=SYSTEM_PROMPT_LATEX_SLOTS,
        input_payload=input_payload,
        validator_fn=_validate,
        model=model,
    )
