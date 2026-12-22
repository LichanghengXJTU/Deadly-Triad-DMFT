#!/usr/bin/env python3
"""Rebuild Stage 5 PDFs from saved Stage 1 and 2 formulas without model or GPU calls.

Requires pdflatex with AMS, mathtools and tcolorbox, plus pdftotext or pypdf.
Run python3 scripts/rebuild_derivation_pdfs.py V0064 V0094 for selected examples.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from agents.agent_latex_slots import build_formula_slots
from core.config_catalog import ConfigCatalog, RLConfigSpec
from core.config_loader import load_workflow_config
from schemas.step_contracts import build_config_summary_tex, build_dmft_step_contracts
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.latex_pdf_validator import LatexPdfSlotValidator
from validators.symbol_validator import SymbolRegistryValidator


def format_display(body: str) -> str:
    # Archived JSON may contain a display delimiter or literal newline before a row.
    body = body.strip()
    if body.startswith("$") and body.endswith("$"):
        body = body[1:-1]
    row_end = "\\\\\n"
    body = re.sub(r"\\+n(?=\s*&)", lambda _: row_end, body)
    body = re.sub(r"(?<!\\)\\\n", lambda _: row_end, body)
    body = re.sub(r"\\\\&\n\s*&", lambda _: row_end + "&", body)
    body = re.sub(r"(?<![\\\s])\n(?=\s*&)", lambda _: row_end, body)
    # K-star already has a superscript. Group it before attaching sector labels.
    body = re.sub(r"K\^\*(?=_\{[^{}]*\}\^)", r"{K^*}", body)
    # A paired scalable delimiter cannot straddle two TeX alignment rows.
    rows = re.split(r"(\\\\\s*&)", body)
    for i, row in enumerate(rows):
        if len(re.findall(r"\\left\b", row)) != len(re.findall(r"\\right\b", row)):
            rows[i] = re.sub(r"\\(?:left|right)\b", r"\\Big", row)
    return "".join(rows)


def rebuild(spec: RLConfigSpec, validator: LatexPdfSlotValidator) -> tuple[bool, str]:
    example = spec.default_output_dir(ROOT)
    cid = spec.config_id
    micro = json.loads((example / "01_microscopic_equations" / f"{cid}_microscopic_equations.json").read_text())
    maths = [json.loads(path.read_text()) for path in sorted((example / "02_math_and_wolfram").glob("Step*_verified.json"))]
    if micro["config_id"] != cid or len(micro["equations"]) != spec.expected_micro_eq_count:
        return False, f"{cid}: Incomplete or mismatched microscopic equations"
    keys, titles, source, route = build_formula_slots(spec, micro["equations"], maths)
    if keys[1:] != [s.slot_key for s in build_dmft_step_contracts(spec)]:
        return False, f"{cid}: Incomplete or mismatched math steps"
    slots = {key: format_display(value) for key, value in source.items()}
    structural = DMFTStructuralValidator()
    ok, msg = structural.validate_micro_system(spec, micro["equations"])
    if not ok:
        return False, f"{cid}: {msg}"
    previous = ""
    for row in maths:
        current = slots[row["slot_key"]]
        ok, msg = structural.validate_math_step(
            spec=spec, step_index=row["step_index"], step_code=row["step_code"],
            conclusion_latex=current, prev_step_latex=previous,
            derivation_notes=row["derivation_chain_summary"],
        )
        if not ok:
            return False, f"{cid}: {msg}"
        previous = current
    output = example / "05_pdf_derivation"
    output.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=output) as work:
        ok, msg, pdf = validator.validate_slots_and_compile(
            config_id=cid, config_summary_tex=build_config_summary_tex(spec),
            dmft_route_title=route, expected_slots=keys, step_titles=titles, filled_slots=slots,
            output_pdf_dir=Path(work),
        )
        if not ok:
            return False, f"{cid}: {msg}"
        for ext in (".aux", ".log", ".tex", ".pdf"):
            file = pdf.with_suffix(ext)
            if file.exists():
                file.replace(output / file.name)
    return True, msg


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("configs", nargs="*", help="Configuration IDs, default all local examples")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    cfg = load_workflow_config()
    catalog = ConfigCatalog(cfg["project"]["classification_tsv"])
    validator = LatexPdfSlotValidator(
        cfg["toolchains"]["pdflatex_bin"],
        SymbolRegistryValidator(ROOT / "src" / "schemas" / "master_symbol_registry.json"),
    )
    ids = args.configs or sorted(p.name[:5] for p in (ROOT / "examples").glob("V????_*") if p.is_dir())
    specs = [catalog.get(cid) for cid in dict.fromkeys(ids)]
    failed = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for ok, msg in pool.map(lambda spec: rebuild(spec, validator), specs):
            print(msg, flush=True)
            failed += int(not ok)
    print(f"{len(specs) - failed}/{len(specs)} PDFs rebuilt")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
