#!/usr/bin/env python3
"""
Comprehensive Static & Quantitative Gatekeeper Audit CLI (`scripts/audit_static_examples.py`).

Applies all 5 upgraded gatekeepers + PDF single-line/overfull layout audit + parameter-math
code audit + measurement integrity checks across every configuration directory
in `--examples-dir` (`examples/V0001_* .. V0264_*`) and reports exact per-configuration
pass/fail diagnostics.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from core.config_catalog import ConfigCatalog
from core.config_loader import load_workflow_config
from schemas.step_contracts import build_dmft_step_contracts
from validators.code_validator import ComputeCodeValidator
from validators.coq_validator import CoqFormalValidator
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.latex_pdf_validator import (
    OVERFULL_FRAME_RE, OVERFULL_VBOX_RE, LatexFormulaSlotPDFValidator, audit_single_line_first_formatting,
    check_pdf_pages, extract_formula_slots,
)
from validators.lean_validator import LeanFormalValidator
from validators.symbol_validator import SymbolRegistryValidator
from validators.wolfram_validator import WolframSymbolicValidator


OVERFULL_HBOX_RE = re.compile(r"Overfull \\hbox \(([0-9.]+)pt too wide\)")


def _check_summary(cid: str, summary: dict, manifest: dict, *, v2: bool) -> None:
    """Validate the measured values, reconstructing revised aggregates from each window."""
    from run_workflow import _validate_comparison_metrics
    from validators.result_audit import PROTOCOL, RETURN, _check_aggregates

    _validate_comparison_metrics(cid, summary)
    if not v2:
        return
    rows = summary["conditions"]
    agg = summary["aggregate_metrics"]
    if any(r.get("comparison_protocol") != PROTOCOL or r.get("return_protocol") != RETURN
           for r in [manifest, summary, *rows]):
        raise ValueError("Different comparison protocol")
    if (manifest.get("config_id") != cid or manifest.get("review_status") != "pending_manual_review"
            or manifest.get("gpu_aggregate_metrics") != agg
            or not summary.get("review_digest")
            or summary["review_digest"] != (manifest.get("supervisor") or {}).get("digest")):
        raise ValueError("Inconsistent result or supervisor identity")
    _check_aggregates(rows, agg)


def _check_agents(cid: str, manifest: dict, isolation: dict) -> None:
    if (manifest.get("config_id") != cid or isolation.get("config_id") != cid
            or isolation.get("all_gatekeepers_passed") is not True
            or manifest.get("all_gatekeepers_passed") is not True
            or any(doc.get(field) is not True for doc in (manifest, isolation)
                   for field in ("zero_memory_sharing_enforced", "zero_locked_fallback_used"))):
        raise ValueError("Inconsistent workflow and agent isolation flags")
    agents = isolation.get("agents", isolation.get("agent_invocations"))
    if (not isinstance(agents, list) or not agents
            or any(doc.get("total_independent_agents_invoked") != len(agents) for doc in (manifest, isolation))
            or len({a["agent_id"] for a in agents}) != len(agents)):
        raise ValueError("Missing or duplicate agent records")
    for agent in agents:
        if (not agent["agent_id"] or agent.get("validator_passed") is not True
                or agent.get("isolated_context") is not True
                or agent.get("used_locked_fallback") is not False
                or type(agent.get("shared_history_messages")) is not int
                or agent["shared_history_messages"] != 0):
            raise ValueError("Agent validation, isolation or fallback violation")


def _audit_run_evidence(root: Path, cid: str, issues: dict) -> None:
    """Run only static checks. Full curve replay is required separately for promotion."""
    from core.manual_review import verify_tracked

    audit = root / "00_audit"
    summary_file = root / "04_compute_and_curves" / "results" / f"{cid}_master_compute_summary.json"
    stage4 = issues["stage4_code_and_gpu_metrics"]
    stage6 = issues["stage6_isolation_audit"]
    try:
        manifest = json.loads((audit / "workflow_run_manifest.json").read_text(encoding="utf-8"))
        isolation = json.loads((audit / "agent_isolation_manifest.json").read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        stage6.append(f"Missing or invalid workflow or isolation manifest ({exc})")
        return
    try:
        summary = json.loads(summary_file.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        stage4.append(f"Missing or invalid {summary_file.name} ({exc})")
        return
    if not all(isinstance(doc, dict) for doc in (manifest, isolation, summary)):
        stage6.append("Invalid run metadata")
        return
    # The original published summaries predate protocol identifiers. An unknown
    # identifier, stale manifest or removed protocol cannot select the old rule.
    v2 = ("comparison_protocol" in summary or "comparison_protocol" in manifest or "review_digest" in summary
          or "review_status" in manifest or (audit / "manual_review.json").exists()
          or (audit / "execution_approval.json").exists())
    try:
        _check_summary(cid, summary, manifest, v2=v2)
    except (AttributeError, KeyError, TypeError, ValueError, ArithmeticError) as exc:
        stage4.append(f"Invalid result evidence ({exc})")
    try:
        _check_agents(cid, manifest, isolation)
        if v2:
            verify_tracked(root)
            report = json.loads((audit / "result_review.json").read_text(encoding="utf-8"))
            if [r["cell_id"] for r in report["condition_records"]] != [r["cell_id"] for r in summary["conditions"]]:
                raise ValueError("Different condition records in the result review")
    except (AttributeError, KeyError, OSError, TypeError, ValueError) as exc:
        stage6.append(f"Invalid agent or manual review evidence ({exc})")


def audit_one_config(
    ex_dir: Path,
    catalog: ConfigCatalog,
    sym_val: SymbolRegistryValidator,
    struct_val: DMFTStructuralValidator,
    wls_val: WolframSymbolicValidator,
    lean_val: LeanFormalValidator,
    coq_val: CoqFormalValidator,
    code_val: ComputeCodeValidator,
    pdf_val: LatexFormulaSlotPDFValidator,
) -> Dict[str, Any]:
    cid = ex_dir.name.split("_", 1)[0]
    spec = catalog.get(cid)
    contracts = build_dmft_step_contracts(spec)
    issues: Dict[str, List[str]] = {
        "stage1_micro_math": [],
        "stage2_dmft_and_wolfram": [],
        "stage3_lean4_and_coq": [],
        "stage4_code_and_gpu_metrics": [],
        "stage5_pdf_layout": [],
        "stage6_isolation_audit": [],
    }

    # Stage 1
    s1_file = ex_dir / "01_microscopic_equations" / f"{cid}_microscopic_equations.json"
    if not s1_file.exists():
        issues["stage1_micro_math"].append("Missing Stage-1 microscopic_equations.json")
    else:
        s1_data = json.loads(s1_file.read_text(encoding="utf-8"))
        eqs = s1_data.get("equations", [])
        ok_st, msg_st = struct_val.validate_micro_system(spec, eqs)
        if not ok_st:
            issues["stage1_micro_math"].append(msg_st)
        for eq in eqs:
            ok_sy, msg_sy = sym_val.validate_latex_formula(eq.get("latex", ""), f"{cid}_{eq.get('eq_id', 'M')}")
            if not ok_sy:
                issues["stage1_micro_math"].append(msg_sy)

    # Stage 2
    s2_dir = ex_dir / "02_math_and_wolfram"
    prev_ltx = ""
    conclusions_by_code: Dict[str, str] = {}
    for c in contracts:
        jf = s2_dir / f"{c.step_code}_verified.json"
        if not jf.exists():
            issues["stage2_dmft_and_wolfram"].append(f"Missing {jf.name}")
            continue
        item = json.loads(jf.read_text(encoding="utf-8"))
        ltx = str(item.get("conclusion_latex", "")).strip()
        wls = str(item.get("wls_script", "")).strip()
        notes = str(item.get("derivation_chain_summary", "")).strip()
        conclusions_by_code[c.step_code] = ltx

        ok_sy, msg_sy = sym_val.validate_latex_formula(ltx, f"{cid}_{c.step_code}")
        if not ok_sy:
            issues["stage2_dmft_and_wolfram"].append(msg_sy)
        ok_st, msg_st = struct_val.validate_math_step(
            spec=spec,
            step_index=c.step_index,
            step_code=c.step_code,
            conclusion_latex=ltx,
            prev_step_latex=prev_ltx,
            derivation_notes=notes,
        )
        if not ok_st:
            issues["stage2_dmft_and_wolfram"].append(msg_st)
        ok_ws, msg_ws = wls_val.verify_step_semantics(
            spec=spec,
            step_index=c.step_index,
            step_code=c.step_code,
            conclusion_latex=ltx,
            wls_code=wls,
        )
        if not ok_ws:
            issues["stage2_dmft_and_wolfram"].append(msg_ws)
        prev_ltx = ltx

    # Stage 3A & 3B
    lean_dir = ex_dir / "03_formal_verification" / "lean4"
    coq_dir = ex_dir / "03_formal_verification" / "coq"
    req_lean_thms: List[str] = []
    req_coq_thms: List[str] = []
    for c in contracts:
        req_lean_thms.append(c.required_lean_theorem)
        req_coq_thms.append(c.required_coq_theorem)
        lf = lean_dir / "ActiveProof" / f"{c.step_code}.lean"
        if not lf.exists():
            issues["stage3_lean4_and_coq"].append(f"Missing Lean {c.step_code}.lean")
        else:
            lsrc = lf.read_text(encoding="utf-8")
            ok_ls, msg_ls, lthms = lean_val.static_audit(lsrc, f"{cid}_Lean_{c.step_code}")
            if not ok_ls or c.required_lean_theorem not in lthms:
                issues["stage3_lean4_and_coq"].append(msg_ls)
            ok_lsem, msg_lsem = lean_val.validate_step_semantics(
                spec=spec,
                step_index=c.step_index,
                step_code=c.step_code,
                required_theorem=c.required_lean_theorem,
                conclusion_latex=conclusions_by_code.get(c.step_code, ""),
                lean_code=lsrc,
            )
            if not ok_lsem:
                issues["stage3_lean4_and_coq"].append(msg_lsem)

        cf = coq_dir / f"{c.step_code}.v"
        if not cf.exists():
            issues["stage3_lean4_and_coq"].append(f"Missing Coq {c.step_code}.v")
        else:
            csrc = cf.read_text(encoding="utf-8")
            ok_cs, msg_cs, cthms = coq_val.static_audit(csrc, f"{cid}_Coq_{c.step_code}")
            if not ok_cs or c.required_coq_theorem not in cthms:
                issues["stage3_lean4_and_coq"].append(msg_cs)
            ok_csem, msg_csem = coq_val.validate_step_semantics(
                spec=spec,
                step_index=c.step_index,
                step_code=c.step_code,
                required_theorem=c.required_coq_theorem,
                conclusion_latex=conclusions_by_code.get(c.step_code, ""),
                coq_code=csrc,
            )
            if not ok_csem:
                issues["stage3_lean4_and_coq"].append(msg_csem)

    lmc = lean_dir / f"MasterChain_{cid}_DMFT.lean"
    if not lmc.exists():
        issues["stage3_lean4_and_coq"].append(f"Missing {lmc.name}")
    else:
        ok_lm, msg_lm = lean_val.audit_master_chain_step_coverage(lmc.read_text(encoding="utf-8"), req_lean_thms, cid)
        if not ok_lm:
            issues["stage3_lean4_and_coq"].append(msg_lm)

    cmc = coq_dir / f"MasterChain_{cid}_DMFT.v"
    if not cmc.exists():
        issues["stage3_lean4_and_coq"].append(f"Missing {cmc.name}")
    else:
        ok_cm, msg_cm = coq_val.audit_master_chain_step_coverage(cmc.read_text(encoding="utf-8"), req_coq_thms, cid)
        if not ok_cm:
            issues["stage3_lean4_and_coq"].append(msg_cm)

    # Stage 4 Code & GPU Metrics
    cdir = ex_dir / "04_compute_and_curves"
    mic_f = cdir / "micro_mc_impl.py"
    mac_f = cdir / "macro_dmft_impl.py"
    mic_b, mic_e = "# === BEGIN_AGENT_MICRO_SLOT ===", "# === END_AGENT_MICRO_SLOT ==="
    is_g = spec.dmft_route == "GAUSSIAN_10_STEP"
    mac_b = "# === BEGIN_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===" if is_g else "# === BEGIN_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
    mac_e = "# === END_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===" if is_g else "# === END_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="

    if not mic_f.exists():
        issues["stage4_code_and_gpu_metrics"].append("Missing micro_mc_impl.py")
    else:
        msrc = mic_f.read_text(encoding="utf-8")
        mslot = msrc.split(mic_b, 1)[1].split(mic_e, 1)[0].strip() if (mic_b in msrc and mic_e in msrc) else msrc
        ok_ms, msg_ms = code_val.validate_micro_semantics(mslot, spec)
        if not ok_ms:
            issues["stage4_code_and_gpu_metrics"].append(msg_ms)
        ok_mp, msg_mp = code_val.validate_parameter_mathematics(msrc, mslot, "micro", spec)
        if not ok_mp:
            issues["stage4_code_and_gpu_metrics"].append(msg_mp)

    if not mac_f.exists():
        issues["stage4_code_and_gpu_metrics"].append("Missing macro_dmft_impl.py")
    else:
        dsrc = mac_f.read_text(encoding="utf-8")
        dslot = dsrc.split(mac_b, 1)[1].split(mac_e, 1)[0].strip() if (mac_b in dsrc and mac_e in dsrc) else dsrc
        ok_ds, msg_ds = code_val.validate_macro_semantics(dslot, spec)
        if not ok_ds:
            issues["stage4_code_and_gpu_metrics"].append(msg_ds)
        ok_dp, msg_dp = code_val.validate_parameter_mathematics(dsrc, dslot, "macro", spec)
        if not ok_dp:
            issues["stage4_code_and_gpu_metrics"].append(msg_dp)

    # Stage 5 PDF Layout & Dual Core Equations
    pdir = ex_dir / "05_pdf_derivation"
    tex_f = pdir / f"{cid}_DMFT_Derivation_Conclusions.tex"
    pdf_f = pdir / f"{cid}_DMFT_Derivation_Conclusions.pdf"
    log_f = pdir / f"{cid}_DMFT_Derivation_Conclusions.log"
    if not (tex_f.exists() and pdf_f.exists()):
        issues["stage5_pdf_layout"].append("Missing .tex or compiled .pdf in 05_pdf_derivation")
    else:
        tex_txt = tex_f.read_text(encoding="utf-8")
        aligned_blocks = extract_formula_slots(tex_txt)
        ok_pages, page_message = check_pdf_pages(pdf_f)
        if not ok_pages:
            issues["stage5_pdf_layout"].append(page_message)
        expected_cnt = 1 + len(contracts)
        if len(aligned_blocks) != expected_cnt:
            issues["stage5_pdf_layout"].append(f"Expected {expected_cnt} aligned formula slots in .tex, got {len(aligned_blocks)}")
        else:
            for idx_b, blk in enumerate(aligned_blocks):
                ok_fmt, msg_fmt = audit_single_line_first_formatting(blk, f"{cid}_SLOT_{idx_b}")
                if not ok_fmt:
                    issues["stage5_pdf_layout"].append(msg_fmt)
                    break
            fin_c = contracts[-1]
            ok_fin_pdf, msg_fin_pdf = struct_val.validate_final_macro_equations(
                spec=spec,
                step_index=fin_c.step_index,
                step_code=fin_c.step_code,
                conclusion_latex=aligned_blocks[-1],
            )
            if not ok_fin_pdf:
                issues["stage5_pdf_layout"].append(f"PDF final box: {msg_fin_pdf}")
        if log_f.exists():
            ltxt = log_f.read_text(encoding="utf-8", errors="replace")
            if OVERFULL_VBOX_RE.search(ltxt) or OVERFULL_FRAME_RE.search(ltxt):
                issues["stage5_pdf_layout"].append("PDF has vertical overflow")
            max_ov = max((float(m.group(1)) for m in OVERFULL_HBOX_RE.finditer(ltxt)), default=0.0)
            if max_ov > 1.0:
                issues["stage5_pdf_layout"].append(f"PDF Overfull \\hbox = {max_ov:.2f}pt > 1.0pt limit")
        _ = pdf_val

    # Stage 4 quantitative checks and Stage 6 review records share the run manifest.
    _audit_run_evidence(ex_dir, cid, issues)
    failed_categories = [k for k, v in issues.items() if v]
    return {
        "config_id": cid,
        "route": spec.dmft_route,
        "tuple": f"({spec.objective},{spec.solver},{spec.behavior},{spec.sampling},{spec.kc},{spec.ka})",
        "passed": not failed_categories,
        "failed_categories": failed_categories,
        "issues": {k: v for k, v in issues.items() if v},
    }


def _example_dirs(base: Path) -> list[Path]:
    """Staged runs use Vxxxx and published examples append the route name."""
    return sorted(d for d in base.glob("V*")
                  if d.is_dir() and re.fullmatch(r"V[0-9]{4}(?:_.+)?", d.name))


def main() -> None:
    ap = argparse.ArgumentParser(description="Run all upgraded static & quantitative gatekeepers on published configuration directories.")
    ap.add_argument("--examples-dir", type=Path, default=REPO_ROOT / "examples")
    ap.add_argument("--out-json", type=Path, default=None)
    ap.add_argument("--max-error-tolerance-pct", type=float, help=argparse.SUPPRESS)
    args = ap.parse_args()
    ex_dirs = _example_dirs(args.examples_dir)
    if not ex_dirs:
        ap.error("No configuration directories found in --examples-dir")

    wf_cfg = load_workflow_config(REPO_ROOT / "configs" / "workflow_config.yaml")
    tc = wf_cfg["toolchains"]
    catalog = ConfigCatalog(Path(wf_cfg["project"]["classification_tsv"]))

    sym_val = SymbolRegistryValidator(SRC_ROOT / "schemas" / "master_symbol_registry.json")
    struct_val = DMFTStructuralValidator()
    wls_val = WolframSymbolicValidator(str(tc.get("wolframscript_bin", "auto")))
    lean_val = LeanFormalValidator(str(tc["lean_bin"]), str(tc["lake_bin"]), Path(tc["lean_workspace_dir"]))
    coq_val = CoqFormalValidator(str(tc["coqc_bin"]), str(tc["coqchk_bin"]), Path(tc["coq_foundations_dir"]))
    code_val = ComputeCodeValidator(str(tc["python_bin"]))
    pdf_val = LatexFormulaSlotPDFValidator(str(tc["pdflatex_bin"]), sym_val)

    results: List[Dict[str, Any]] = []
    cat_counts: Dict[str, int] = {}

    for d in ex_dirs:
        rec = audit_one_config(
            d, catalog, sym_val, struct_val, wls_val, lean_val, coq_val, code_val, pdf_val
        )
        results.append(rec)
        for fc in rec["failed_categories"]:
            cat_counts[fc] = cat_counts.get(fc, 0) + 1

    passed_cnt = sum(1 for r in results if r["passed"])
    failed_ids = [r["config_id"] for r in results if r["failed_categories"]]
    failed_cnt = len(failed_ids)
    summary = {
        "examples_dir": str(args.examples_dir),
        "total_audited": len(results),
        "passed_count": passed_cnt,
        "failed_count": failed_cnt,
        "failure_counts_by_category": cat_counts,
        "failed_config_ids": failed_ids,
        "records": results,
    }
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    print("=" * 96)
    print(f"STATIC & QUANTITATIVE GATEKEEPER AUDIT | Total={len(results)} | PASS={passed_cnt} | FAIL={failed_cnt}")
    print(f"Category failure breakdown: {cat_counts}")
    print("=" * 96)
    for r in results:
        if r["failed_categories"]:
            first_msg = next(iter(r["issues"].values()))[0]
            print(f"  [FAIL] {r['config_id']} {r['tuple']} -> {r['failed_categories']} | e.g. {first_msg[:120]}")


if __name__ == "__main__":
    main()
