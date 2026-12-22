#!/usr/bin/env python3
"""
Comprehensive Static & Quantitative Gatekeeper Audit CLI (`scripts/audit_static_examples.py`).

Applies all 5 upgraded gatekeepers + PDF single-line/overfull layout audit + parameter-math
code audit + multi-quantile accuracy circuit breakers across every configuration directory
in `--examples-dir` (`examples/V0001_* .. V0132_*`) and reports exact per-configuration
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
    tol: float,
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

    sum_f = cdir / "results" / f"{cid}_master_compute_summary.json"
    if not sum_f.exists():
        issues["stage4_code_and_gpu_metrics"].append(f"Missing {sum_f.name}")
    else:
        ms = json.loads(sum_f.read_text(encoding="utf-8"))
        agg = ms.get("aggregate_metrics") or {}
        conds = ms.get("conditions") or []
        c2_rows = [r for r in conds if r.get("regime_category") == "HIGH_N_GLOBAL_C2"]
        s1_c2_rows = [r for r in c2_rows if r.get("suite_id") == "S1_EnvFeature_4x4"]

        for label, val, cap in (
            ("S1_Dyn_P50", agg.get("env_feature_4x4_median_dyn_l2_err_pct"), tol),
            ("S1_Noise_P50", agg.get("env_feature_4x4_median_noise_30kx30k_err_pct"), tol),
            ("C2_Dyn_P50", agg.get("c2_satisfied_median_dyn_l2_err_pct"), tol),
            ("C2_Noise_P50", agg.get("c2_satisfied_median_noise_30kx30k_err_pct"), tol),
        ):
            if val is None or float(val) > cap:
                issues["stage4_code_and_gpu_metrics"].append(f"{label}={val}% > {cap}%")

        if c2_rows:
            c2_d_vals = sorted(float(r["full_T1000_dyn_l2_err_pct"]) for r in c2_rows if r.get("full_T1000_dyn_l2_err_pct") is not None)
            c2_n_vals = sorted(
                max(0.0, float(r["full_T1000_noise_frob_err_pct"]) - 0.75 * max(0.0, float(r.get("max_mc_half_split_cov_pct") or 0.0)))
                for r in c2_rows
                if r.get("full_T1000_noise_frob_err_pct") is not None
            )
            if c2_d_vals:
                p95_d = c2_d_vals[min(len(c2_d_vals) - 1, int(0.95 * (len(c2_d_vals) - 1)))]
                if p95_d > 1.5 * tol:
                    issues["stage4_code_and_gpu_metrics"].append(f"C2_Dyn_P95={p95_d:.3f}% > {1.5 * tol:.1f}%")
            if c2_n_vals:
                p95_n = c2_n_vals[min(len(c2_n_vals) - 1, int(0.95 * (len(c2_n_vals) - 1)))]
                if p95_n > 1.8 * tol:
                    issues["stage4_code_and_gpu_metrics"].append(f"C2_Noise_Excess_P95={p95_n:.3f}% > {1.8 * tol:.1f}%")
        for r in s1_c2_rows:
            d_v = r.get("full_T1000_dyn_l2_err_pct")
            n_v = r.get("full_T1000_noise_frob_err_pct")
            hs_v = max(0.0, float(r.get("max_mc_half_split_cov_pct") or 0.0))
            if d_v is not None and float(d_v) > 1.6 * tol:
                issues["stage4_code_and_gpu_metrics"].append(f"S1_C2_Cell `{r['cell_id']}` Dyn={d_v}% > {1.6 * tol:.1f}%")
            if n_v is not None and max(0.0, float(n_v) - 0.75 * hs_v) > 2.0 * tol:
                issues["stage4_code_and_gpu_metrics"].append(
                    f"S1_C2_Cell `{r['cell_id']}` Noise={n_v}% (HalfSplit={hs_v}%) exceeds MC-calibrated cap {2.0 * tol:.1f}%"
                )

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

    # Stage 6 Audit Manifest
    mf_f = ex_dir / "00_audit" / "workflow_run_manifest.json"
    iso_f = ex_dir / "00_audit" / "agent_isolation_manifest.json"
    if not (mf_f.exists() and iso_f.exists()):
        issues["stage6_isolation_audit"].append("Missing workflow_run_manifest.json or agent_isolation_manifest.json")
    else:
        mf = json.loads(mf_f.read_text(encoding="utf-8"))
        iso = json.loads(iso_f.read_text(encoding="utf-8"))
        if not (mf.get("all_gatekeepers_passed") and mf.get("zero_memory_sharing_enforced") and mf.get("zero_locked_fallback_used", True)):
            issues["stage6_isolation_audit"].append("Manifest gatekeeper/isolation/zero-fallback flag violation")
        if any(int(rec.get("shared_history_messages", 1)) != 0 for rec in iso.get("agent_invocations", [])):
            issues["stage6_isolation_audit"].append("Non-zero shared_history_messages detected in agent_isolation_manifest.json")

    failed_categories = [k for k, v in issues.items() if v]
    return {
        "config_id": cid,
        "route": spec.dmft_route,
        "tuple": f"({spec.objective},{spec.solver},{spec.behavior},{spec.sampling},{spec.kc},{spec.ka})",
        "passed": len(failed_categories) == 0,
        "failed_categories": failed_categories,
        "issues": {k: v for k, v in issues.items() if v},
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Run all upgraded static & quantitative gatekeepers across V0001..V0132.")
    ap.add_argument("--examples-dir", type=Path, default=REPO_ROOT / "examples")
    ap.add_argument("--out-json", type=Path, default=None)
    ap.add_argument("--max-error-tolerance-pct", type=float, default=10.0)
    args = ap.parse_args()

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

    ex_dirs = sorted(args.examples_dir.glob("V0*_*"))
    results: List[Dict[str, Any]] = []
    cat_counts: Dict[str, int] = {}

    for d in ex_dirs:
        rec = audit_one_config(
            d, catalog, sym_val, struct_val, wls_val, lean_val, coq_val, code_val, pdf_val, float(args.max_error_tolerance_pct)
        )
        results.append(rec)
        for fc in rec["failed_categories"]:
            cat_counts[fc] = cat_counts.get(fc, 0) + 1

    passed_cnt = sum(1 for r in results if r["passed"])
    failed_cnt = len(results) - passed_cnt
    summary = {
        "examples_dir": str(args.examples_dir),
        "total_audited": len(results),
        "passed_count": passed_cnt,
        "failed_count": failed_cnt,
        "failure_counts_by_category": cat_counts,
        "failed_config_ids": [r["config_id"] for r in results if not r["passed"]],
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
        if not r["passed"]:
            first_msg = next(iter(r["issues"].values()))[0]
            print(f"  [FAIL] {r['config_id']} {r['tuple']} -> {r['failed_categories']} | e.g. {first_msg[:120]}")


if __name__ == "__main__":
    main()
