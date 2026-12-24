#!/usr/bin/env python3
"""
Master Orchestrator CLI for Deadly Triad - DMFT: Tightly Constrained Multi-Agent
DMFT Derivation, Evidence-Bound Pre-GPU Review,
Dual Formal Verification (Lean 4 & Coq 8.20), Multi-Config Shared-GPU 104-Condition
Matrix & Contrast-Line Computation, and Local Formula-Slot PDF Paradigm (v3.3).

Single-Command Auto-Routing Usage (safe across 5+ simultaneous terminals on 1 GPU card):
  ./bin/dmft-derive V0001
  ./bin/dmft-derive V0031 --from-stage 4
"""
from __future__ import annotations

import argparse
import fcntl
import gzip
import hashlib
import json
import math
import os
import re
import sys
import time
import traceback
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import yaml

SRC_ROOT = Path(__file__).resolve().parent
REPO_ROOT = SRC_ROOT.parent
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from agents.agent00_micro import run_agent00_micro_equations
from agents.agent_compute_codes import (
    _bind_skeleton_constants,
    _inject_slot,
    run_two_independent_compute_code_agents,
)
from agents.agent_coq_steps import build_coq_master_chain_source, run_all_coq_step_agents
from agents.agent_latex_slots import run_latex_pdf_slot_agent
from agents.agent_lean_steps import build_lean_master_chain_source, run_all_lean_step_agents
from agents.agent_math_steps import run_all_math_step_agents
from core.config_catalog import ConfigCatalog, RLConfigSpec
from core.config_loader import load_workflow_config
from core.console_logger import AnsiPalette, WorkflowConsoleLogger, sanitize_public_log_text
from core.gpu_pool_manager import DynamicGPUPoolManager
from core.server_orchestrator import InsufficientCapacity, RemoteGPUOrchestrator
from core.stateless_agent import StatelessAgentEngine
from core.usage import UsageLedger
from core.supervisor import classification, supervise
from validators.residual_alignment import stabilize_d_residual
from validators.trace_observation import normalize_trace_observation
from validators.operator_alignment import audit_alignment, audit_text
from schemas.step_contracts import StepContract, build_dmft_step_contracts
from validators.code_validator import ComputeCodeValidator
from validators.coq_validator import CoqFormalValidator
from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.latex_pdf_validator import LatexPdfSlotValidator
from validators.lean_validator import LeanFormalValidator
from validators.symbol_validator import SymbolRegistryValidator
from validators.wolfram_validator import WolframSymbolicValidator


def _summarize_grid_blueprint(grid_cfg: Dict[str, Any]) -> Dict[str, Any]:
    suite_parts: List[str] = []
    total_cells = 0
    if "suites" in grid_cfg:
        for s_obj in grid_cfg["suites"]:
            sid_short = str(s_obj["suite_id"]).split("_")[0]
            cnt = 0
            if "matrix_expansion" in s_obj:
                mx = s_obj["matrix_expansion"]
                cnt += len(mx.get("environments", [])) * len(mx.get("feature_families", []))
            if "archetype_env_expansion" in s_obj:
                ax = s_obj["archetype_env_expansion"]
                cnt += len(ax.get("environments", [])) * len(ax.get("archetypes", []))
            if "phase_feature_expansion" in s_obj:
                px = s_obj["phase_feature_expansion"]
                cnt += len(px.get("feature_families", [])) * len(px.get("phases", []))
            cnt += len(s_obj.get("cells", []))
            total_cells += cnt
            suite_parts.append(f"{sid_short}={cnt}")
        num_suites = len(grid_cfg["suites"])
    else:
        ef = grid_cfg.get("env_feature_matrix", {})
        c1 = (len(ef.get("environments", [])) * len(ef.get("feature_families", []))) if ef.get("enabled", True) else 0
        c2 = len(grid_cfg.get("deadly_triad_intensity_sweep", []))
        total_cells = c1 + c2
        num_suites = (1 if c1 else 0) + (1 if c2 else 0)
        suite_parts = [f"EF4x4={c1}", f"DTSweep={c2}"]

    contrast_lines = grid_cfg.get("contrast_lines", [])
    return {
        "total_cells": total_cells,
        "num_suites": num_suites,
        "num_contrast_lines": len(contrast_lines),
        "suite_breakdown_str": " | ".join(suite_parts),
    }


_CERT_LOG_RE = re.compile(
    r"✓ \[CERTIFIED\]\s+(?P<agent_id>\S+)\s+(?P<lat>[0-9.]+)s\s*\|\s*tries=(?P<tries>\d+)\s*\|\s*(?P<ptok>\d+)\+(?P<ctok>\d+)\s+tok"
)


def _parse_historical_certified_stats(
    console_log_path: Path, extra_log_paths: Optional[List[Path]] = None
) -> Dict[str, Tuple[int, int, float, int]]:
    """Extracts `(prompt_tokens, completion_tokens, latency_sec, tries)` from prior `[CERTIFIED]` log lines."""
    stats: Dict[str, Tuple[int, int, float, int]] = {}
    candidates: List[Path] = []
    if extra_log_paths:
        candidates.extend(extra_log_paths)
    candidates.append(console_log_path)
    for p_log in candidates:
        if not p_log.exists():
            continue
        try:
            for line in p_log.read_text(encoding="utf-8", errors="replace").splitlines():
                if "[LOCKED-REPAIR]" in line or "Certified via locked repair" in line:
                    continue
                m = _CERT_LOG_RE.search(line)
                if m:
                    stats[m.group("agent_id")] = (
                        int(m.group("ptok")),
                        int(m.group("ctok")),
                        float(m.group("lat")),
                        int(m.group("tries")),
                    )
        except OSError:
            pass
    return stats


def _reverify_stage1_checkpoint(
    *,
    spec: RLConfigSpec,
    out_root: Path,
    symbol_validator: SymbolRegistryValidator,
    structural_validator: DMFTStructuralValidator,
    engine: StatelessAgentEngine,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
) -> Dict[str, Any]:
    p = out_root / "01_microscopic_equations" / f"{spec.config_id}_microscopic_equations.json"
    if not p.exists():
        raise FileNotFoundError(f"Cannot resume past Stage 1: missing `{p}`")
    raw = p.read_text(encoding="utf-8")
    data = json.loads(raw)
    eqs = data.get("equations", [])
    if len(eqs) != spec.expected_micro_eq_count:
        raise RuntimeError(f"Stage 1 checkpoint `{p}` has {len(eqs)} equations, expected {spec.expected_micro_eq_count}")
    for idx, item in enumerate(eqs, start=1):
        ok_s, msg_s = symbol_validator.validate_latex_formula(str(item.get("latex", "")), f"{spec.config_id}_M{idx}")
        if not ok_s:
            raise RuntimeError(f"Stage 1 checkpoint failed SymbolRegistryValidator: {msg_s}")
    from validators.operator_alignment import audit_micro_symbols
    issues = audit_micro_symbols(spec, data.get("new_subscripted_symbols", []))
    if issues:
        raise ValueError(" | ".join(issues))
    ok_st, msg_st = structural_validator.validate_micro_system(spec, eqs)
    if not ok_st:
        raise RuntimeError(f"Stage 1 checkpoint failed DMFTStructuralValidator: {msg_st}")

    aid = f"Agent00_MicroRLSystem_{spec.config_id}"
    pt, ct, lat, tr = hist_stats.get(aid, (0, 0, 0.0, 1))
    engine.record_verified_checkpoint_agent(
        agent_id=aid,
        stage="Stage1_MicroscopicEquations",
        role="Initial Microscopic RL Equation System Formulator",
        output_text=raw,
        validator_notes=f"Symbol Registry + {msg_st}",
        prompt_tokens=pt,
        completion_tokens=ct,
        latency_seconds=lat,
        attempt_count=tr,
    )
    return data


def _reverify_stage2_checkpoint(
    *,
    spec: RLConfigSpec,
    contracts: List[StepContract],
    out_root: Path,
    symbol_validator: SymbolRegistryValidator,
    structural_validator: DMFTStructuralValidator,
    wolfram_validator: WolframSymbolicValidator,
    engine: StatelessAgentEngine,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
) -> List[Dict[str, Any]]:
    s2_dir = out_root / "02_math_and_wolfram"
    results: List[Dict[str, Any]] = []
    prev_conclusion = ""
    for contract in contracts:
        jf = s2_dir / f"{contract.step_code}_verified.json"
        if not jf.exists():
            raise FileNotFoundError(f"Cannot resume past Stage 2: missing `{jf}`")
        raw = jf.read_text(encoding="utf-8")
        item = json.loads(raw)
        ltx = str(item.get("conclusion_latex", "")).strip(" \n")
        wls = str(item.get("wls_script", "")).strip()
        notes = str(item.get("derivation_chain_summary", "")).strip()

        issues = audit_text(spec, contract.step_code, wls, "wls")
        if issues:
            raise ValueError(" | ".join(issues))
        ok_sym, msg_sym = symbol_validator.validate_latex_formula(ltx, f"{spec.config_id}_{contract.step_code}")
        if not ok_sym:
            raise RuntimeError(f"Stage 2 checkpoint `{contract.step_code}` failed SymbolRegistry: {msg_sym}")
        ok_st, msg_st = structural_validator.validate_math_step(
            spec=spec,
            step_index=contract.step_index,
            step_code=contract.step_code,
            conclusion_latex=ltx,
            prev_step_latex=prev_conclusion,
            derivation_notes=notes,
        )
        if not ok_st:
            raise RuntimeError(f"Stage 2 checkpoint `{contract.step_code}` failed DMFTStructuralValidator: {msg_st}")
        for req_tag in contract.required_wls_assertions:
            if f'"{req_tag}"' not in wls and f"'{req_tag}'" not in wls:
                raise RuntimeError(f"Stage 2 checkpoint `{contract.step_code}` missing Wolfram tag `{req_tag}`")
        ok_wls, msg_wls, checks = wolfram_validator.verify_wls_script(wls, f"{spec.config_id}_{contract.step_code}")
        if not ok_wls:
            raise RuntimeError(f"Stage 2 checkpoint `{contract.step_code}` failed WolframSymbolicValidator: {msg_wls}")
        if not set(contract.required_wls_assertions).issubset(checks):
            raise ValueError(f"{contract.step_code}: missing executed assertion")
        ok_wsem, msg_wsem = wolfram_validator.verify_step_semantics(
            spec=spec,
            step_index=contract.step_index,
            step_code=contract.step_code,
            conclusion_latex=ltx,
            wls_code=wls,
        )
        if not ok_wsem:
            raise RuntimeError(f"Stage 2 checkpoint `{contract.step_code}` failed Wolfram semantic binding: {msg_wsem}")

        item["wolfram_checks"] = checks
        results.append(item)
        prev_conclusion = ltx

        aid = f"Agent{contract.step_index:02d}_MathWolfram_{contract.step_code}_{spec.config_id}"
        pt, ct, lat, tr = hist_stats.get(aid, (0, 0, 0.0, 1))
        engine.record_verified_checkpoint_agent(
            agent_id=aid,
            stage="Stage2_MathAndWolframDerivation",
            role=f"Sequentially Chained Math & Wolfram Symbolic Agent for {contract.step_code}",
            output_text=raw,
            validator_notes=f"SymbolRegistry + DMFTStructuralAudit + WolframKernel ({len(checks)} checks) passed.",
            prompt_tokens=pt,
            completion_tokens=ct,
            latency_seconds=lat,
            attempt_count=tr,
        )
    return results


def _reverify_stage3a_lean_checkpoint(
    *,
    spec: RLConfigSpec,
    contracts: List[StepContract],
    out_root: Path,
    lean_validator: LeanFormalValidator,
    engine: StatelessAgentEngine,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
) -> Dict[str, Any]:
    lean_dir = out_root / "03_formal_verification" / "lean4"
    lean_records: List[Dict[str, Any]] = []
    lean_files: Dict[str, str] = {}
    for c in contracts:
        lf = lean_dir / "ActiveProof" / f"{c.step_code}.lean"
        if not lf.exists():
            raise FileNotFoundError(f"Cannot resume past Stage 3A: missing `{lf}`")
        src = lf.read_text(encoding="utf-8")
        ok_s, msg_s, thms = lean_validator.static_audit(src, c.step_code)
        if not ok_s or c.required_lean_theorem not in thms:
            raise RuntimeError(f"Stage 3A checkpoint `{lf}` failed static audit: {msg_s}")
        ok_lsem, msg_lsem = lean_validator.validate_step_semantics(
            spec=spec,
            step_index=c.step_index,
            step_code=c.step_code,
            required_theorem=c.required_lean_theorem,
            conclusion_latex=(out_root / "02_math_and_wolfram" / f"{c.step_code}_conclusion.tex").read_text(),
            lean_code=src,
        )
        if not ok_lsem:
            raise RuntimeError(f"Stage 3A checkpoint `{lf}` failed semantic binding: {msg_lsem}")
        lean_files[c.step_code] = src
        lean_records.append(
            {
                "step_index": c.step_index,
                "step_code": c.step_code,
                "theorem_name": c.required_lean_theorem,
                "all_theorems": thms,
                "lean_code": src,
            }
        )
    lean_master = build_lean_master_chain_source(spec, lean_records)
    ok_lean, log_lean = lean_validator.compile_and_audit_full_chain(
        config_id=spec.config_id,
        step_files=lean_files,
        master_code=lean_master,
        required_step_theorems=[r["theorem_name"] for r in lean_records],
        output_lean_dir=lean_dir,
    )
    if not ok_lean:
        raise RuntimeError(f"Stage 3A checkpoint failed Lean 4 kernel audit:\n{log_lean}")
    for r in lean_records:
        aid = f"Agent_Lean4_{r['step_code']}_{spec.config_id}"
        pt, ct, lat, tr = hist_stats.get(aid, (0, 0, 0.0, 1))
        engine.record_verified_checkpoint_agent(
            agent_id=aid,
            stage="Stage3A_Lean4FormalVerification",
            role=f"Independent Lean 4 Formal Verification Agent for {r['step_code']}",
            output_text=r["lean_code"],
            validator_notes="Lean 4.15 kernel + #print axioms + Anti-Vacuity PASS",
            prompt_tokens=pt,
            completion_tokens=ct,
            latency_seconds=lat,
            attempt_count=tr,
        )
    return {
        "step_records": lean_records,
        "master_file": str(lean_dir / f"MasterChain_{spec.config_id}_DMFT.lean"),
        "verification_log_file": str(lean_dir / "verification_log.txt"),
    }


def _reverify_stage3b_coq_checkpoint(
    *,
    spec: RLConfigSpec,
    contracts: List[StepContract],
    out_root: Path,
    coq_validator: CoqFormalValidator,
    engine: StatelessAgentEngine,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
) -> Dict[str, Any]:
    coq_dir = out_root / "03_formal_verification" / "coq"
    coq_records: List[Dict[str, Any]] = []
    coq_files: Dict[str, str] = {}
    for c in contracts:
        cf = coq_dir / f"{c.step_code}.v"
        if not cf.exists():
            raise FileNotFoundError(f"Cannot resume past Stage 3B: missing `{cf}`")
        src = cf.read_text(encoding="utf-8")
        ok_c, msg_c, thms = coq_validator.static_audit(src, c.step_code)
        if not ok_c or c.required_coq_theorem not in thms:
            raise RuntimeError(f"Stage 3B checkpoint `{cf}` failed static audit: {msg_c}")
        ok_csem, msg_csem = coq_validator.validate_step_semantics(
            spec=spec,
            step_index=c.step_index,
            step_code=c.step_code,
            required_theorem=c.required_coq_theorem,
            conclusion_latex=(out_root / "02_math_and_wolfram" / f"{c.step_code}_conclusion.tex").read_text(),
            coq_code=src,
        )
        if not ok_csem:
            raise RuntimeError(f"Stage 3B checkpoint `{cf}` failed semantic binding: {msg_csem}")
        coq_files[c.step_code] = src
        coq_records.append(
            {
                "step_index": c.step_index,
                "step_code": c.step_code,
                "theorem_name": c.required_coq_theorem,
                "all_theorems": thms,
                "coq_code": src,
            }
        )
    coq_master = build_coq_master_chain_source(spec, coq_records)
    ok_coq, log_coq = coq_validator.compile_and_audit_full_chain(
        config_id=spec.config_id,
        step_files=coq_files,
        master_code=coq_master,
        required_step_theorems=[r["theorem_name"] for r in coq_records],
        output_coq_dir=coq_dir,
    )
    if not ok_coq:
        raise RuntimeError(f"Stage 3B checkpoint failed Coq 8.20 kernel/coqchk audit:\n{log_coq}")
    for r in coq_records:
        aid = f"Agent_Coq820_{r['step_code']}_{spec.config_id}"
        pt, ct, lat, tr = hist_stats.get(aid, (0, 0, 0.0, 1))
        engine.record_verified_checkpoint_agent(
            agent_id=aid,
            stage="Stage3B_Coq820FormalVerification",
            role=f"Independent Coq 8.20 Formal Verification Agent for {r['step_code']}",
            output_text=r["coq_code"],
            validator_notes="Coq 8.20 coqc + standalone coqchk -silent -o + Anti-Vacuity PASS",
            prompt_tokens=pt,
            completion_tokens=ct,
            latency_seconds=lat,
            attempt_count=tr,
        )
    return {
        "step_records": coq_records,
        "master_file": str(coq_dir / f"MasterChain_{spec.config_id}_DMFT.v"),
        "verification_log_file": str(coq_dir / "verification_log.txt"),
    }


def _reverify_stage3_checkpoints(
    *,
    spec: RLConfigSpec,
    contracts: List[StepContract],
    out_root: Path,
    lean_validator: LeanFormalValidator,
    coq_validator: CoqFormalValidator,
    engine: StatelessAgentEngine,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    lean_summary = _reverify_stage3a_lean_checkpoint(
        spec=spec,
        contracts=contracts,
        out_root=out_root,
        lean_validator=lean_validator,
        engine=engine,
        hist_stats=hist_stats,
    )
    coq_summary = _reverify_stage3b_coq_checkpoint(
        spec=spec,
        contracts=contracts,
        out_root=out_root,
        coq_validator=coq_validator,
        engine=engine,
        hist_stats=hist_stats,
    )
    return lean_summary, coq_summary


def _prepare_resume(audit_dir: Path, *, from_stage: int, reuse_code: bool) -> bool:
    """Retain a receipt only for exact replay. The supervisor must still verify it."""
    (audit_dir / "workflow_run_manifest.json").unlink(missing_ok=True)
    receipt = audit_dir / "execution_approval.json"
    if from_stage == 5 or (from_stage == 4 and reuse_code and receipt.exists()):
        return True
    receipt.unlink(missing_ok=True)
    return False


def _approved_code_pair(compute_dir: Path, spec: RLConfigSpec, micro: str, macro: str) -> bool:
    """Preserve the exact reviewed sources on a GPU or presentation retry."""
    receipt = compute_dir.parent / "00_audit" / "execution_approval.json"
    if not receipt.exists():
        return False
    approval = json.loads(receipt.read_text(encoding="utf-8"))
    if approval.get("config_id") != spec.config_id:
        raise ValueError("Mismatched approval for cached implementation")
    for name, code in (("micro_mc_impl.py", micro), ("macro_dmft_impl.py", macro)):
        if approval["sha256"].get(name) != hashlib.sha256(code.encode()).hexdigest():
            raise ValueError(f"Cached {name} changed after review. Rebuild and review before execution.")
    return True


def _reverify_stage4_code_checkpoints(
    *,
    spec: RLConfigSpec,
    compute_dir: Path,
    micro_template_path: Path,
    macro_template_path: Path,
    code_validator: ComputeCodeValidator,
    engine: StatelessAgentEngine,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
    submitted_hashes: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    micro_f = compute_dir / "micro_mc_impl.py"
    macro_f = compute_dir / "macro_dmft_impl.py"
    if not (micro_f.exists() and macro_f.exists()):
        raise FileNotFoundError(f"Cannot reuse Stage 4 compute code: missing `{micro_f}` or `{macro_f}`!")

    aid_mic = f"Agent_Code_MicroMC_{spec.config_id}"
    aid_mac = f"Agent_Code_MacroDMFT_{spec.config_id}"
    if aid_mic not in hist_stats or aid_mac not in hist_stats:
        raise RuntimeError(
            f"Refusing `--reuse-certified-stage4-code` for {spec.config_id}: prior genuine LLM certification "
            f"entries for `{aid_mic}` and/or `{aid_mac}` not found in `workflow_console.log`!"
        )

    mic_b, mic_e = "# === BEGIN_AGENT_MICRO_SLOT ===", "# === END_AGENT_MICRO_SLOT ==="
    is_gauss = spec.dmft_route == "GAUSSIAN_10_STEP"
    mac_b = "# === BEGIN_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===" if is_gauss else "# === BEGIN_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
    mac_e = "# === END_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===" if is_gauss else "# === END_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="

    old_mic_src = micro_f.read_text(encoding="utf-8")
    old_mac_src = macro_f.read_text(encoding="utf-8")
    if mic_b not in old_mic_src or mic_e not in old_mic_src:
        raise RuntimeError(f"Slot markers `{mic_b}`..`{mic_e}` missing in `{micro_f}`!")
    if mac_b not in old_mac_src or mac_e not in old_mac_src:
        raise RuntimeError(f"Slot markers `{mac_b}`..`{mac_e}` missing in `{macro_f}`!")

    mic_slot = old_mic_src.split(mic_b, 1)[1].split(mic_e, 1)[0].strip()
    mac_slot = old_mac_src.split(mac_b, 1)[1].split(mac_e, 1)[0].strip()

    reviewed = _approved_code_pair(compute_dir, spec, old_mic_src, old_mac_src)
    if submitted_hashes is not None:
        for name, code in ((micro_f.name, old_mic_src), (macro_f.name, old_mac_src)):
            if hashlib.sha256(code.encode()).hexdigest() != submitted_hashes.get(name):
                raise ValueError(f"{name} changed while retrieving the pending review")
    preserve_pair = reviewed or submitted_hashes is not None
    if not preserve_pair:
        mic_slot = stabilize_d_residual(mic_slot, spec)
        if not is_gauss:
            mac_slot = stabilize_d_residual(mac_slot, spec)
    ok_ms, msg_ms = code_validator.validate_micro_semantics(mic_slot, spec)
    if not ok_ms:
        raise RuntimeError(f"Cached micro slot failed semantic audit: {msg_ms}")
    ok_cs, msg_cs = code_validator.validate_macro_semantics(mac_slot, spec)
    if not ok_cs:
        raise RuntimeError(f"Cached macro slot failed semantic audit: {msg_cs}")

    if preserve_pair:
        new_mic, new_mac = old_mic_src, old_mac_src
    else:
        bound_mic = _bind_skeleton_constants(micro_template_path.read_text(encoding="utf-8"), spec)
        bound_mac = _bind_skeleton_constants(macro_template_path.read_text(encoding="utf-8"), spec)
        new_mic = _inject_slot(bound_mic, mic_b, mic_e, mic_slot)
        new_mac = _inject_slot(bound_mac, mac_b, mac_e, mac_slot)
        new_mic = normalize_trace_observation(new_mic, spec, "micro")
        new_mac = normalize_trace_observation(new_mac, spec, "macro")

    ok_ma, msg_ma = code_validator.validate_ast(new_mic, "run_micro_mc_condition", "macro_dmft_impl", f"{spec.config_id}_micro")
    if not ok_ma:
        raise RuntimeError(msg_ma)
    ok_mp, msg_mp = code_validator.validate_parameter_mathematics(new_mic, mic_slot, "micro", spec)
    if not ok_mp:
        raise RuntimeError(msg_mp)
    ok_ca, msg_ca = code_validator.validate_ast(new_mac, "run_macro_dmft_condition", "micro_mc_impl", f"{spec.config_id}_macro")
    if not ok_ca:
        raise RuntimeError(msg_ca)
    ok_cp, msg_cp = code_validator.validate_parameter_mathematics(new_mac, mac_slot, "macro", spec)
    if not ok_cp:
        raise RuntimeError(msg_cp)

    if not preserve_pair:
        micro_f.write_text(new_mic, encoding="utf-8")
        macro_f.write_text(new_mac, encoding="utf-8")

    preflight = {}
    for role in ("micro", "macro"):
        ok, diagnostic = code_validator.run_local_smoke_test(compute_dir, role, spec)
        if not ok:
            raise RuntimeError(diagnostic)
        preflight[role] = diagnostic
    ok_cg, msg_cg = code_validator.run_cross_module_consistency_gate(compute_dir, spec)
    if not ok_cg:
        raise RuntimeError(msg_cg)

    pt1, ct1, lat1, tr1 = hist_stats[aid_mic]
    engine.record_verified_checkpoint_agent(
        agent_id=aid_mic,
        stage="Stage4_ComputeCodeGeneration",
        role="Independent 10,000-Trajectory Microscopic Monte Carlo Code Synthesis Agent",
        output_text=mic_slot,
        validator_notes=f"{msg_ms} | {msg_mp.strip().splitlines()[-1]}",
        prompt_tokens=pt1,
        completion_tokens=ct1,
        latency_seconds=lat1,
        attempt_count=tr1,
    )
    pt2, ct2, lat2, tr2 = hist_stats[aid_mac]
    engine.record_verified_checkpoint_agent(
        agent_id=aid_mac,
        stage="Stage4_ComputeCodeGeneration",
        role="Independent Macroscopic Dynamical & Noise Matrix Solver Synthesis Agent",
        output_text=mac_slot,
        validator_notes=f"{msg_cs} | {msg_cp.strip().splitlines()[-1]}",
        prompt_tokens=pt2,
        completion_tokens=ct2,
        latency_seconds=lat2,
        attempt_count=tr2,
    )
    return {
        "micro_code_file": str(micro_f),
        "micro_code_sha256": hashlib.sha256(new_mic.encode("utf-8")).hexdigest(),
        "macro_code_file": str(macro_f),
        "micro_parameter_check_output": msg_mp.strip(),
        "macro_parameter_check_output": msg_cp.strip(),
        "pre_ssh_consistency_output": msg_cg,
        "preflight": preflight,
    }


def _validate_comparison_metrics(config_id: str, summary: dict) -> None:
    """Check coverage and numeric integrity. Error magnitudes are measurements."""
    rows = summary["conditions"]
    if (summary.get("config_id") != config_id or summary.get("total_grid_conditions") != 104
            or len(rows) != 104 or len({row["cell_id"] for row in rows}) != 104):
        raise ValueError(f"{config_id}: incomplete or mismatched 104-condition comparison")
    agg = summary["aggregate_metrics"]
    for group in ("env_feature_4x4", "c2_satisfied"):
        for metric in ("dyn_l2_err_pct", "noise_full_matrix_err_pct"):
            key = f"{group}_median_{metric}"
            # Original releases also used a fixed-size label for covariance.
            if agg.get(key, agg.get(key.replace("full_matrix", "30kx30k"))) is None:
                raise ValueError(f"{config_id}: missing required metric {key}")
    for row in (agg, *rows):
        for key, value in row.items():
            if value is None or not key.endswith(("_err_pct", "_norm_order_ratio", "_excess_over_mc_pct",
                                                  "max_mc_half_split_cov_pct")):
                continue
            if type(value) not in (float, int) or not math.isfinite(value) or value < 0:
                raise ValueError(f"{config_id} {row.get('cell_id', 'aggregate')}: invalid metric {key}")


def _render_results(root: Path, cid: str, summary: dict) -> None:
    from core.concurrency_guard import local_cpu_slot
    from templates.remote_grid_runner import _try_render_plots
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    from render_all_conditions_atlas import render_atlas, render_suite_figures
    results = root / "04_compute_and_curves" / "results"
    with local_cpu_slot():
        with gzip.open(results / f"{cid}_macro_micro_averaged_curves.json.gz", "rt") as f:
            curves = json.load(f)
        _try_render_plots(results, cid, summary["conditions"], curves, summary["contrast_lines"])
        del curves
        for render in (render_atlas, render_suite_figures):
            stats = render(root)
            if not stats["ok"] or stats["cells"] != len(summary["conditions"]):
                raise ValueError(f"Incomplete figure coverage for {cid}")


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Tightly Constrained Multi-Agent DMFT Derivation, Reviewed Full-Grid GPU Execution & 104-Condition Grid Workflow (v3.2)"
    )
    ap.add_argument(
        "config_id",
        type=str,
        help="RL configuration ID in V0001..V1584 (accepts V0031, V0020, v31, 31, etc.; auto-detects trace & output folder)",
    )
    ap.add_argument(
        "--output-dir",
        type=Path,
        default=None,
        help="Optional target output directory (auto-resolves to <workspace_root>/examples/<Vxxxx>_Gaussian_DMFT or <Vxxxx>_NonGaussian_NGQ_DMFT when omitted)",
    )
    ap.add_argument(
        "--workflow-config",
        type=Path,
        default=REPO_ROOT / "configs" / "workflow_config.yaml",
        help="Path to workflow_config.yaml",
    )
    ap.add_argument(
        "--grid-config",
        type=Path,
        default=REPO_ROOT / "configs" / "deadly_triad_grid.yaml",
        help="Path to deadly_triad_grid.yaml",
    )
    ap.add_argument(
        "--from-stage",
        type=int,
        default=1,
        choices=[1, 2, 3, 4, 5],
        help="Deterministically re-verify all prior stage artifacts via full compilers/gatekeepers and resume execution at stage N (default: 1)",
    )
    ap.add_argument(
        "--model",
        type=str,
        default=None,
        help="Optional DeepSeek model override (defaults to deepseek-flash)",
    )
    ap.add_argument(
        "--reasoning-effort",
        type=str,
        default=None,
        choices=["max"],
        help="Optional DeepSeek reasoning effort override (defaults to max)",
    )
    # Older launchers still pass this option. It never changes the result audit.
    ap.add_argument("--max-error-tolerance-pct", type=float, help=argparse.SUPPRESS)
    ap.add_argument("--derive-only", action="store_true", help="Stop after the last mathematical step. No proof or GPU certification.")
    ap.add_argument("--preflight-only", action="store_true",
                    help="Run both proof chains and local code checks. Stop before supervisor review and GPU execution.")
    ap.add_argument(
        "--skip-remote-gpu",
        action="store_true",
        help="Skip remote GPU matrix-grid execution (useful for local derivation & formal verification dry-runs)",
    )
    ap.add_argument(
        "--disable-async-micro-mc",
        action="store_true",
        help=argparse.SUPPRESS,
    )
    ap.add_argument(
        "--cell-workers",
        type=int,
        default=None,
        help="Optional override for remote GPU intra-config cell worker processes (defaults to workflow_config.yaml remote_cell_workers)",
    )
    ap.add_argument(
        "--reuse-certified-stage4-code",
        action="store_true",
        help="Re-bind and re-verify existing certified Stage-4 isolated agent slots through all 5 local gatekeepers before GPU run",
    )
    ap.add_argument(
        "--max-parallel-agents",
        type=int,
        default=None,
        help="Optional override for max_parallel_independent_agents per config process",
    )
    ap.add_argument(
        "--disable-gpu-pool",
        action="store_true",
        help="Bypass DynamicGPUPoolManager and use only single remote_gpu_server",
    )
    ap.add_argument(
        "--no-color",
        action="store_true",
        help="Disable ANSI terminal colors in console log output",
    )
    args = ap.parse_args()
    if args.preflight_only and (args.derive_only or args.from_stage == 5):
        ap.error("--preflight-only requires a run through Stage 4")
    if args.derive_only or args.preflight_only:
        args.skip_remote_gpu = True

    t_start = time.monotonic()
    wf_cfg: Dict[str, Any] = load_workflow_config(args.workflow_config)
    grid_cfg: Dict[str, Any] = yaml.safe_load(args.grid_config.read_text(encoding="utf-8"))

    server_cfg = dict(wf_cfg["remote_gpu_server"])
    if args.cell_workers is not None:
        server_cfg["remote_cell_workers"] = max(1, int(args.cell_workers))
    remote_cell_workers = max(1, int(server_cfg.get("remote_cell_workers", 2)))

    catalog = ConfigCatalog(Path(wf_cfg["project"]["classification_tsv"]))
    spec = catalog.get(args.config_id)
    classification(spec)

    auto_resolved_out_dir = args.output_dir is None
    if not auto_resolved_out_dir:
        out_root = args.output_dir.resolve()
    else:
        ws_root = Path(wf_cfg["project"].get("workspace_root") or REPO_ROOT)
        out_root = Path(wf_cfg["project"]["cluster_state_dir"]) / "runs" / spec.config_id

    data_root = Path(wf_cfg["project"].get("data_root") or (REPO_ROOT / "data")).resolve()
    if out_root == data_root or data_root in out_root.parents:
        raise ValueError(f"Refusing to write into read-only data directory: {out_root}")

    published = (REPO_ROOT / "examples").resolve()
    if out_root == published or published in out_root.parents:
        raise ValueError("Stage the run separately. Published examples require individual review before replacement.")
    out_root.mkdir(parents=True, exist_ok=True)
    audit_dir = out_root / "00_audit"
    audit_dir.mkdir(parents=True, exist_ok=True)

    # Exclusive OS-level file lock preventing dual concurrent runs on the SAME configuration
    # while allowing 5-16+ terminals on DIFFERENT configurations (V0001..V0005+) concurrently!
    lock_path = audit_dir / ".workflow.lock"
    lock_fh = lock_path.open("a+", encoding="utf-8")
    try:
        fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        lock_fh.seek(0)
        holder = lock_fh.read().strip() or "unknown PID"
        sys.stderr.write(
            f"[FATAL CONCURRENCY LOCK] Another `dmft_derive {spec.config_id}` process ({holder}) is already running in `{out_root}`!\n"
            "Wait for it to finish before launching a second run on the same configuration.\n"
        )
        sys.exit(2)
    lock_fh.seek(0)
    lock_fh.truncate()
    lock_fh.write(f"pid={os.getpid()} started={time.strftime('%Y-%m-%dT%H:%M:%S%z')}\n")
    lock_fh.flush()

    # Recover only by ID. Never overwrite a submission while its review is in flight.
    from core.independent_review import history, retrieve_pending
    previous = history(audit_dir)
    # A completed review stays local, including when DeepSeek checks a correction.
    if not args.skip_remote_gpu and not previous and not wf_cfg.get("supervisor", {}).get("api_key"):
        raise RuntimeError("The first joint review requires OPENAI_API_KEY or supervisor.api_key in the private workflow config")
    submitted_hashes = None
    if previous and "review" not in previous[-1]:
        if (args.skip_remote_gpu or args.from_stage != 4 or not args.reuse_certified_stage4_code
                or (audit_dir / "execution_approval.json").exists()):
            raise ValueError("Resume the submitted review with --from-stage 4 --reuse-certified-stage4-code")
        from core.supervisor import build_bundle
        submitted = build_bundle(spec, out_root, grid_cfg, SRC_ROOT / "templates/remote_grid_runner.py")
        submitted_hashes = retrieve_pending(submitted, audit_dir, wf_cfg["supervisor"], UsageLedger(audit_dir))

    if args.derive_only and args.from_stage == 1 and (audit_dir / "workflow_console.log").exists():
        logger_msg = "A prior run exists. Resume its checkpoints explicitly with --from-stage 2."
        sys.stderr.write(logger_msg + "\n")
        sys.exit(2)
    console_log_path = audit_dir / "workflow_console.log"
    wlog_dir = Path(wf_cfg["project"].get("cluster_state_dir") or (ws_root / ".cluster_state")) / "worker_logs"
    extra_wlogs = sorted(wlog_dir.glob(f"{spec.config_id}_try*.log")) if wlog_dir.exists() else []
    hist_stats = _parse_historical_certified_stats(console_log_path, extra_wlogs) if args.from_stage > 1 else {}
    if args.from_stage == 1 and console_log_path.exists():
        console_log_path.unlink()
    logger = WorkflowConsoleLogger(enable_color=not args.no_color, log_file_path=console_log_path)

    llm_cfg = wf_cfg["llm_api"]
    tc_cfg = wf_cfg["toolchains"]
    primary_model = args.model or str(llm_cfg["primary_math_model"])
    aux_model = args.model or str(llm_cfg.get("fast_auxiliary_model", primary_model))
    raw_esc = llm_cfg.get("escalation_math_model")
    escalation_model = primary_model if args.model else (str(raw_esc) if raw_esc else primary_model)

    thinking_mode = str(llm_cfg.get("thinking_mode", "enabled")).strip().lower()
    reasoning_effort = (args.reasoning_effort or str(llm_cfg.get("reasoning_effort", "max"))).strip().lower()
    if ({primary_model, escalation_model, aux_model} != {"deepseek-flash"}
            or reasoning_effort != "max" or thinking_mode != "enabled"
            or llm_cfg.get("allow_locked_fallback")):
        raise ValueError("This workflow requires DeepSeek Flash with max reasoning on every attempt and no fallback.")
    if not llm_cfg.get("api_key"):
        raise ValueError("Missing DeepSeek credentials")
    max_tokens = int(llm_cfg.get("max_tokens", 65536)) if llm_cfg.get("max_tokens") else 65536
    max_workers = (
        max(1, int(args.max_parallel_agents))
        if args.max_parallel_agents is not None
        else int(llm_cfg.get("max_parallel_independent_agents", 6))
    )
    allow_locked_fallback = bool(llm_cfg.get("allow_locked_fallback", False))

    gpu_pool_mgr: Optional[DynamicGPUPoolManager] = None
    if not args.skip_remote_gpu and not args.disable_gpu_pool:
        gpu_pool_mgr = DynamicGPUPoolManager.from_workflow_config(
            wf_cfg, logger=logger, auto_probe_if_missing=True
        )

    compute_dir = out_root / "04_compute_and_curves"
    total_expected_agents = 1 + 3 * spec.num_dmft_steps + 2 + 1
    grid_summary = _summarize_grid_blueprint(grid_cfg)

    logger.log_startup_banner(
        spec=spec,
        out_root=out_root,
        total_expected_agents=total_expected_agents,
        primary_model=primary_model,
        escalation_model=str(escalation_model) if escalation_model else None,
        aux_model=aux_model,
        max_workers=max_workers,
        grid_summary=grid_summary,
        skip_remote_gpu=args.skip_remote_gpu,
        thinking_mode=thinking_mode,
        reasoning_effort=reasoning_effort,
        async_micro_mc_enabled=False,
        remote_cell_workers=remote_cell_workers,
    )
    if args.from_stage > 1:
        logger.info(
            "VERIFIED-RESUME",
            f"Exclusive process lock acquired (`{lock_path.name}`) | Resuming at `--from-stage {args.from_stage}` "
            "after deterministic compiler & gatekeeper re-verification of all prior stages.",
            AnsiPalette.B_YELLOW,
        )
    if auto_resolved_out_dir:
        trace_reason = (
            f"Emphatic trace detected (kc={spec.kc}, ka={spec.ka})"
            if spec.has_emphatic_trace
            else f"No multiplicative trace (kc={spec.kc}, ka={spec.ka})"
        )
        logger.info(
            "AUTO-ROUTE",
            f"Parsed `{args.config_id}` -> `{spec.config_id}` | {trace_reason} => `{spec.default_folder_name}` -> {out_root}",
            AnsiPalette.B_MAGENTA if spec.has_emphatic_trace else AnsiPalette.B_GREEN,
        )
    else:
        logger.info(
            "CUSTOM-OUT",
            f"Parsed `{args.config_id}` -> `{spec.config_id}` ({spec.dmft_route}) | Explicit --output-dir -> {out_root}",
            AnsiPalette.B_CYAN,
        )

    ledger = UsageLedger(audit_dir)
    replay = _prepare_resume(audit_dir, from_stage=args.from_stage,
                             reuse_code=args.reuse_certified_stage4_code)

    current_stage = "Initialization & Toolchain Check"
    try:
        engine = StatelessAgentEngine(
            base_url=str(llm_cfg["base_url"]),
            api_key=str(llm_cfg["api_key"]),
            default_model=primary_model,
            escalation_model=str(escalation_model) if escalation_model else None,
            temperature=float(llm_cfg.get("temperature", 0.0)),
            thinking_mode=thinking_mode,
            reasoning_effort=reasoning_effort,
            max_tokens=max_tokens,
            timeout_seconds=int(llm_cfg.get("timeout_seconds", 360)),
            max_repair_retries=int(llm_cfg.get("max_repair_retries", 4)),
            ledger=ledger,
            allow_locked_fallback=allow_locked_fallback,
            logger=logger,
        )

        registry_path = SRC_ROOT / "schemas" / "master_symbol_registry.json"
        symbol_validator = SymbolRegistryValidator(registry_path)
        structural_validator = DMFTStructuralValidator()
        wolfram_validator = WolframSymbolicValidator(str(tc_cfg.get("wolframscript_bin", "auto")))
        lean_validator = LeanFormalValidator(
            lean_bin=str(tc_cfg["lean_bin"]),
            lake_bin=str(tc_cfg["lake_bin"]),
            lean_workspace_dir=Path(tc_cfg["lean_workspace_dir"]),
        )
        coq_validator = CoqFormalValidator(
            coqc_bin=str(tc_cfg["coqc_bin"]),
            coqchk_bin=str(tc_cfg["coqchk_bin"]),
            coq_foundations_dir=Path(tc_cfg["coq_foundations_dir"]),
        )
        code_validator = ComputeCodeValidator(python_bin=str(tc_cfg["python_bin"]))
        latex_validator = LatexPdfSlotValidator(
            pdflatex_bin=str(tc_cfg["pdflatex_bin"]),
            symbol_validator=symbol_validator,
        )
        logger.info(
            "TOOLCHAINS",
            f"Verified gatekeepers (allow_locked_fallback={allow_locked_fallback}): SymbolRegistry | DMFTStructuralAudit | "
            "Wolfram(AntiTautology+3ptSpot) | Lean4(AntiVacuity) | Coq8.20(coqc+coqchk+AntiVacuity) | PyTorch-FP64(5-Layer) | pdflatex",
            AnsiPalette.B_BLUE,
        )

        contracts = build_dmft_step_contracts(spec)
        compute_dir = out_root / "04_compute_and_curves"

        # ---------------------------------------------------------------------
        # Stage 1: Agent 00 — Unique 1-to-1 Initial Microscopic RL Equations
        # ---------------------------------------------------------------------
        current_stage = "Stage 1/6 — Agent 00 (Microscopic RL Equation System)"
        t1 = time.monotonic()
        logger.log_stage_header(
            "STAGE 1 / 6",
            f"Initial Microscopic RL Equation System ({spec.config_id} -> {spec.expected_micro_eq_count} Equations, Sectors={','.join(spec.active_sectors)})",
            "Gatekeeper: MasterSymbolRegistry + DMFTStructuralValidator (Zero Pre-Baked Equation Blueprint)",
        )
        if args.from_stage <= 1:
            micro_res = run_agent00_micro_equations(
                engine=engine,
                spec=spec,
                registry_path=registry_path,
                symbol_validator=symbol_validator,
                structural_validator=structural_validator,
                output_dir=out_root / "01_microscopic_equations",
                model=primary_model,
            )
        else:
            micro_res = _reverify_stage1_checkpoint(
                spec=spec,
                out_root=out_root,
                symbol_validator=symbol_validator,
                structural_validator=structural_validator,
                engine=engine,
                hist_stats=hist_stats,
            )
        logger.log_micro_equations_summary(micro_res)
        logger.success("STAGE 1 PASS", f"Certified {micro_res['equation_count']} microscopic equations in {time.monotonic() - t1:.2f}s.")

        # ---------------------------------------------------------------------
        # Stage 2: Sequential Causal Chain of 10/11 Isolated Math + Wolfram Agents
        # ---------------------------------------------------------------------
        current_stage = "Stage 2/6 — Sequential Causal DMFT Math + Wolfram Symbolic Derivation Agents"
        t2 = time.monotonic()
        logger.log_stage_header(
            "STAGE 2 / 6",
            f"Sequential Causal DMFT Derivation Chain (Step 01 -> ... -> Step {len(contracts):02d}) & Wolfram Verification",
            f"Route: {spec.dmft_route} | Gatekeeper: SymbolRegistry + DMFTStructuralValidator + Wolfram Anti-Tautology & 3-Point Numerical Spot-Check",
        )
        if args.from_stage <= 2:
            s1_json_p = out_root / "01_microscopic_equations" / f"{spec.config_id}_microscopic_equations.json"
            s2_resume_mtime = s1_json_p.stat().st_mtime if (args.from_stage == 2 and s1_json_p.exists()) else None
            math_results = run_all_math_step_agents(
                engine=engine,
                spec=spec,
                contracts=contracts,
                micro_eqs=micro_res["equations"],
                symbol_validator=symbol_validator,
                structural_validator=structural_validator,
                wolfram_validator=wolfram_validator,
                output_dir=out_root / "02_math_and_wolfram",
                max_workers=max_workers,
                model=primary_model,
                min_source_mtime=s2_resume_mtime,
            )
        else:
            math_results = _reverify_stage2_checkpoint(
                spec=spec,
                contracts=contracts,
                out_root=out_root,
                symbol_validator=symbol_validator,
                structural_validator=structural_validator,
                wolfram_validator=wolfram_validator,
                engine=engine,
                hist_stats=hist_stats,
            )
        total_wls_checks = sum(len(r["wolfram_checks"]) for r in math_results)
        logger.log_math_steps_summary(math_results)
        logger.success(
            "STAGE 2 PASS",
            f"All {len(math_results)} sequential causal DMFT steps, structural checks & {total_wls_checks} Wolfram AssertZero identities verified in {time.monotonic() - t2:.2f}s.",
        )

        # ---------------------------------------------------------------------
        if args.derive_only:
            (audit_dir / "draft_ready.json").write_text(json.dumps({"config_id": spec.config_id, "steps": len(math_results)}))
            logger.info("DRAFT", "Derivation ready for formal verification. No execution approval.")
            return

        # Stage 3A & 3B: Lean 4.15 + Coq 8.20 Formal Verification
        # ---------------------------------------------------------------------
        if args.from_stage <= 3:
            if args.from_stage in (2, 3):
                from core.proof_cache import stage_candidates
                count = stage_candidates(out_root, spec)
                logger.info("PROOFS", f"Rechecking {count} individual drafts for matching mathematical inputs.")
            current_stage = "Stage 3A/6 — Lean 4.15.0 Formal Verification Agents"
            t3a = time.monotonic()
            logger.log_stage_header(
                "STAGE 3A / 6",
                f"Lean 4.15.0 + Mathlib Step-by-Step Formal Proofs ({len(contracts)} Isolated Agents, Zero Pre-Solved Modules)",
                "Gatekeeper: Anti-Vacuity Audit + Read-Only Lean 4 Compiler per module + Multi-Sector `MasterChain` + `#print axioms` (0 sorry, 0 custom axiom)",
            )
            lean_dir_chk = out_root / "03_formal_verification" / "lean4"
            lean_log_chk = lean_dir_chk / "verification_log.txt"
            s2_files_chk = sorted((out_root / "02_math_and_wolfram").glob("[Ss]tep*_verified.json"))
            s2_max_mtime = max((p.stat().st_mtime for p in s2_files_chk), default=0.0)
            s2_step_mtimes: Optional[Dict[str, float]] = None
            if args.from_stage in (2, 3):
                s2_step_mtimes = {}
                for c_st in contracts:
                    jf_st = out_root / "02_math_and_wolfram" / f"{c_st.step_code}_verified.json"
                    if jf_st.exists():
                        s2_step_mtimes[c_st.step_code] = jf_st.stat().st_mtime
            lean_summary = None
            if (
                args.from_stage == 3
                and (lean_dir_chk / f"MasterChain_{spec.config_id}_DMFT.lean").exists()
                and lean_log_chk.exists()
                and lean_log_chk.stat().st_mtime >= s2_max_mtime
            ):
                try:
                    lean_summary = _reverify_stage3a_lean_checkpoint(
                        spec=spec,
                        contracts=contracts,
                        out_root=out_root,
                        lean_validator=lean_validator,
                        engine=engine,
                        hist_stats=hist_stats,
                    )
                    logger.info(
                        "STAGE 3A REUSE",
                        f"Deterministically re-verified fresh Lean 4.15 MasterChain checkpoint for {spec.config_id}.",
                        AnsiPalette.B_GREEN,
                    )
                except Exception as lean_reverify_exc:
                    logger.warn(
                        "STAGE 3A RE-RUN",
                        f"Lean 4 checkpoint re-verification fell back to fresh synthesis: {lean_reverify_exc}",
                    )
                    lean_summary = None
            if lean_summary is None:
                lean_summary = run_all_lean_step_agents(
                    engine=engine,
                    spec=spec,
                    contracts=contracts,
                    math_results=math_results,
                    lean_validator=lean_validator,
                    output_lean_dir=lean_dir_chk,
                    max_workers=max_workers,
                    model=primary_model,
                    min_source_mtime=(s2_max_mtime if args.from_stage == 3 else None),
                    per_step_source_mtimes=s2_step_mtimes,
                )
            logger.log_formal_stage_summary(
                prover_name="LEAN 4.15",
                step_records=lean_summary["step_records"],
                master_file=lean_summary["master_file"],
                log_file=lean_summary["verification_log_file"],
                zero_obligation_badge="0 sorry | 0 custom axiom | Anti-Vacuity PASS | #print axioms PASS",
            )
            logger.success("STAGE 3A PASS", f"Lean 4 MasterChain & kernel axiom audit certified in {time.monotonic() - t3a:.2f}s.")

            current_stage = "Stage 3B/6 — Coq 8.20.1 Formal Verification Agents"
            t3b = time.monotonic()
            logger.log_stage_header(
                "STAGE 3B / 6",
                f"Coq 8.20.1 Step-by-Step Formal Proofs & Kernel Checker ({len(contracts)} Isolated Agents, Zero Pre-Solved Modules)",
                "Gatekeeper: Anti-Vacuity Audit + `coqc` compilation + Multi-Sector `MasterChain` + standalone `coqchk -silent -o` (0 Admitted, 0 custom Axiom)",
            )
            coq_summary = run_all_coq_step_agents(
                engine=engine,
                spec=spec,
                contracts=contracts,
                math_results=math_results,
                coq_validator=coq_validator,
                output_coq_dir=out_root / "03_formal_verification" / "coq",
                max_workers=max_workers,
                model=primary_model,
                min_source_mtime=(s2_max_mtime if args.from_stage == 3 else None),
                per_step_source_mtimes=s2_step_mtimes,
            )
            logger.log_formal_stage_summary(
                prover_name="COQ 8.20",
                step_records=coq_summary["step_records"],
                master_file=coq_summary["master_file"],
                log_file=coq_summary["verification_log_file"],
                zero_obligation_badge="0 Admitted | 0 custom Axiom | Anti-Vacuity PASS | coqchk -silent -o PASS",
            )
            logger.success("STAGE 3B PASS", f"Coq 8.20 MasterChain & standalone coqchk kernel audit certified in {time.monotonic() - t3b:.2f}s.")
        else:
            current_stage = "Stage 3/6 — Deterministic Re-Verification of Lean 4 & Coq 8.20 Checkpoints"
            t3 = time.monotonic()
            logger.log_stage_header(
                "STAGE 3A & 3B / 6",
                f"Lean 4.15.0 & Coq 8.20.1 Full Kernel Re-Verification ({len(contracts)} Modules Each + MasterChains)",
                "Gatekeeper: Anti-Vacuity Audit + Read-Only Lean 4 + `#print axioms` + `coqc` + `coqchk -silent -o`",
            )
            lean_summary, coq_summary = _reverify_stage3_checkpoints(
                spec=spec,
                contracts=contracts,
                out_root=out_root,
                lean_validator=lean_validator,
                coq_validator=coq_validator,
                engine=engine,
                hist_stats=hist_stats,
            )
            logger.log_formal_stage_summary(
                prover_name="LEAN 4.15",
                step_records=lean_summary["step_records"],
                master_file=lean_summary["master_file"],
                log_file=lean_summary["verification_log_file"],
                zero_obligation_badge="0 sorry | 0 custom axiom | Anti-Vacuity PASS | #print axioms PASS",
            )
            logger.log_formal_stage_summary(
                prover_name="COQ 8.20",
                step_records=coq_summary["step_records"],
                master_file=coq_summary["master_file"],
                log_file=coq_summary["verification_log_file"],
                zero_obligation_badge="0 Admitted | 0 custom Axiom | Anti-Vacuity PASS | coqchk -silent -o PASS",
            )
            logger.success("STAGE 3A+3B PASS", f"Re-verified Lean 4 & Coq 8.20 full proof chains in {time.monotonic() - t3:.2f}s.")

        # ---------------------------------------------------------------------
        # Stage 4. Neither full-grid arm can start while a review is pending.
        current_stage = "Stage 4/6 - Code generation and cross-checks"
        runner = SRC_ROOT / "templates" / "remote_grid_runner.py"
        if args.from_stage == 5 or args.reuse_certified_stage4_code:
            if replay:
                # The digest covers the runner shipped for this exact execution.
                snapshot = compute_dir / runner.name
                if snapshot.is_file():
                    runner = snapshot
                supervise(spec, out_root, grid_cfg, runner, wf_cfg["supervisor"], ledger, resume_only=True)
            code_summary = _reverify_stage4_code_checkpoints(
                submitted_hashes=submitted_hashes,
                spec=spec, compute_dir=compute_dir,
                micro_template_path=SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py",
                macro_template_path=SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py",
                code_validator=code_validator, engine=engine, hist_stats=hist_stats,
            )
        else:
            code_summary = run_two_independent_compute_code_agents(
                engine=engine, spec=spec, micro_eqs=micro_res["equations"], math_results=math_results,
                prior_micro_stats=(hist_stats.get(f"Agent_Code_MicroMC_{spec.config_id}")
                                   if args.from_stage >= 3 and not (compute_dir / "macro_dmft_impl.py").exists()
                                   and not (audit_dir / "execution_approval.json").exists() else None),
                micro_template_path=SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py",
                macro_template_path=SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py",
                code_validator=code_validator, output_compute_dir=compute_dir, model=aux_model,
            )
        checks = code_summary["preflight"]
        for role in ("micro", "macro"):
            logger.info("FP64", f"{role} {checks[role]}")
        check_record = {
            "config_id": spec.config_id, "fp64": checks,
            "paired": code_summary["pre_ssh_consistency_output"],
            "sha256": {file: hashlib.sha256((compute_dir / file).read_bytes()).hexdigest()
                       for file in ("micro_mc_impl.py", "macro_dmft_impl.py")},
        }
        (audit_dir / "code_preflight.json").write_text(json.dumps(check_record, indent=2), encoding="utf-8")
        logger.info("CROSS-CHECK", code_summary["pre_ssh_consistency_output"])
        if args.preflight_only:
            issues = audit_alignment(spec.config_id, out_root)
            if issues:
                raise ValueError("\n".join(issues))
            logger.info("PREFLIGHT", "Local verification completed. Supervisor review and GPU approval pending.")
            return
        gpu_summary = {}
        approval = None
        report = None
        if args.skip_remote_gpu:
            issues = audit_alignment(spec.config_id, out_root)
            if issues:
                raise ValueError("\n".join(issues))
            logger.warn("LOCAL ONLY", "No supervisor or GPU approval will be issued.")
        else:
            from validators.result_audit import audit_results, render_comparison_report
            current_stage = "Independent pre-GPU mathematical review"
            approval = supervise(spec, out_root, grid_cfg, runner, wf_cfg["supervisor"], ledger,
                                 resume_only=replay)
            logger.info("REVIEW", f"Approved {approval['digest']}. Usage so far {ledger.summary()}")
            current_stage = "Full GPU grid and per-condition checks"
            results_dir = compute_dir / "results"
            if args.from_stage == 5:
                gpu_summary = json.loads((results_dir / f"{spec.config_id}_master_compute_summary.json").read_text())
            else:
                from core.gpu_pool_manager import grid_vram_gib
                floor = grid_vram_gib(spec)
                def execute(target):
                    guarded = dict(target, min_vram_gib=max(floor, int(target.get("min_vram_gib", 0))))
                    return RemoteGPUOrchestrator(guarded, logger=logger).execute_remote_grid_and_fetch(
                        config_id=spec.config_id, local_compute_dir=compute_dir,
                        grid_dict=grid_cfg, runner_template_path=runner, approval=approval)
                if gpu_pool_mgr is None:
                    gpu_summary = execute(server_cfg)
                else:
                    excluded = set()
                    while True:
                        with gpu_pool_mgr.acquire_gpu_lease(
                            config_id=spec.config_id, phase="full", excluded_server_ids=excluded,
                            min_vram_gib=floor,
                            prefer_large_memory=spec.sampling == "M" and spec.dmft_route == "GAUSSIAN_10_STEP",
                        ) as lease:
                            supervise(spec, out_root, grid_cfg, runner, wf_cfg["supervisor"], ledger, resume_only=True)
                            try:
                                gpu_summary = execute(lease.server_cfg)
                                break
                            except InsufficientCapacity as exc:
                                logger.warn("CAPACITY", str(exc))
                                excluded.add(lease.card.server_id)
            if gpu_summary.get("review_digest") != approval["digest"]:
                raise ValueError("GPU result does not match the reviewed inputs")
            report = audit_results(spec.config_id, results_dir, grid_cfg)
            _validate_comparison_metrics(spec.config_id, gpu_summary)
            (audit_dir / "result_review.json").write_text(json.dumps(report, indent=2, allow_nan=False))
            (results_dir / f"{spec.config_id}_comparison.md").write_text(
                render_comparison_report(gpu_summary, report), encoding="utf-8")
            _render_results(out_root, spec.config_id, gpu_summary)
            logger.success("GRID", f"Checked {report['conditions']} conditions. Manual review pending.")

        # ---------------------------------------------------------------------
        # Stage 5: Locked Formula-Slot LaTeX PDF Compilation (`pdflatex` local)
        # ---------------------------------------------------------------------
        current_stage = "Stage 5/6 — Locked Formula-Slot LaTeX PDF Compilation"
        t5 = time.monotonic()
        logger.log_stage_header(
            "STAGE 5 / 6",
            f"Locked Formula-Slot LaTeX Assembly & Local `pdflatex` Compilation ({1 + len(contracts)} Formula Slots)",
            "Gatekeeper: Exact Slot Completeness + DMFTStructuralValidator (Final Macro Eqs) + MasterSymbolRegistry + Zero-Prose PDF Build",
        )
        pdf_summary = run_latex_pdf_slot_agent(
            engine=engine,
            spec=spec,
            micro_eqs=micro_res["equations"],
            math_results=math_results,
            latex_validator=latex_validator,
            structural_validator=structural_validator,
            output_pdf_dir=out_root / "05_pdf_derivation",
            model=aux_model,
        )
        pdf_p = Path(pdf_summary["pdf_path"])
        pdf_kb = (pdf_p.stat().st_size / 1024.0) if pdf_p.exists() else 0.0
        logger.success("STAGE 5 PASS", f"Compiled derivation PDF ({pdf_kb:.1f} KB) in {time.monotonic() - t5:.2f}s -> {pdf_p}")

        # ---------------------------------------------------------------------
        # Stage 6: Export Cryptographic Zero-Memory-Sharing Agent Audit Manifest
        # ---------------------------------------------------------------------
        current_stage = "Stage 6/6 — Cryptographic Zero-Memory-Sharing Audit Manifest"
        isolation_manifest = engine.export_audit_manifest(
            dest_path=audit_dir / "agent_isolation_manifest.json",
            config_id=spec.config_id,
            dmft_route=spec.dmft_route,
        )

        results_dir = compute_dir / "results"
        run_manifest = {
            "config_id": spec.config_id,
            "config_spec": spec.to_dict(),
            "dmft_route": spec.dmft_route,
            "num_dmft_steps": spec.num_dmft_steps,
            "resumed_from_stage": args.from_stage,
            "llm_routing": {
                "primary_model": primary_model,
                "escalation_model": escalation_model,
                "aux_model": aux_model,
                "thinking_mode": thinking_mode,
                "reasoning_effort": reasoning_effort,
                "allow_locked_fallback": allow_locked_fallback,
                "max_parallel_independent_agents": max_workers,
            },
            "supervisor": approval,
            "estimated_model_cost": ledger.summary(),
            "comparison_protocol": gpu_summary.get("comparison_protocol"),
            "return_protocol": gpu_summary.get("return_protocol"),
            "review_status": "pending_manual_review" if approval else "local_draft",
            "remote_cell_workers": remote_cell_workers,
            "executed_server_id": gpu_summary.get("executed_server_id") if gpu_summary else None,
            "executed_card_uid": gpu_summary.get("executed_card_uid") if gpu_summary else None,
            "total_independent_agents_invoked": isolation_manifest["total_independent_agents_invoked"],
            "zero_memory_sharing_enforced": isolation_manifest["zero_memory_sharing_enforced"],
            "zero_locked_fallback_used": isolation_manifest.get("zero_locked_fallback_used", True),
            "all_gatekeepers_passed": bool(approval and report and isolation_manifest["all_gatekeepers_passed"]),
            "deliverables": {
                "microscopic_equations_json": str(out_root / "01_microscopic_equations" / f"{spec.config_id}_microscopic_equations.json"),
                "wolfram_wls_dir": str(out_root / "02_math_and_wolfram"),
                "lean4_master_chain": lean_summary["master_file"],
                "lean4_verification_log": lean_summary["verification_log_file"],
                "coq_master_chain": coq_summary["master_file"],
                "coq_verification_log": coq_summary["verification_log_file"],
                "micro_mc_code": code_summary["micro_code_file"],
                "macro_dmft_code": code_summary["macro_code_file"],
                "gpu_compute_summary": str(results_dir / f"{spec.config_id}_master_compute_summary.json") if not args.skip_remote_gpu else None,
                "gpu_all_conditions_csv": str(results_dir / f"{spec.config_id}_grid_all_conditions_metrics.csv") if not args.skip_remote_gpu else None,
                "gpu_contrast_lines_json": str(results_dir / f"{spec.config_id}_contrast_lines_index.json") if not args.skip_remote_gpu else None,
                "gpu_contrast_lines_plot": str(results_dir / f"{spec.config_id}_contrast_lines_panels.png") if not args.skip_remote_gpu else None,
                "derivation_pdf": pdf_summary["pdf_path"],
                "result_review": str(audit_dir / "result_review.json") if report else None,
                "comparison_report": str(results_dir / f"{spec.config_id}_comparison.md") if report else None,
                "atlas": str(results_dir / f"{spec.config_id}_all_conditions_atlas.png") if report else None,
                "suite_figures": str(results_dir / "suite_figures") if report else None,
                "agent_isolation_manifest": str(audit_dir / "agent_isolation_manifest.json"),
                "workflow_console_log": str(console_log_path),
            },
            "gpu_aggregate_metrics": gpu_summary.get("aggregate_metrics") if gpu_summary else None,
            "total_wall_seconds": round(time.monotonic() - t_start, 3),
        }
        for key, value in run_manifest["deliverables"].items():
            if value and Path(value).resolve().is_relative_to(out_root.resolve()):
                run_manifest["deliverables"][key] = str(Path(value).resolve().relative_to(out_root.resolve()))
        (audit_dir / "workflow_run_manifest.json").write_text(
            sanitize_public_log_text(json.dumps(run_manifest, indent=2, ensure_ascii=False)),
            encoding="utf-8",
        )

        logger.log_final_dashboard(
            run_manifest=run_manifest,
            isolation_manifest=isolation_manifest,
            gpu_summary=gpu_summary if gpu_summary else None,
        )

    except Exception as exc:
        tb_tail = "".join(traceback.format_exception(type(exc), exc, exc.__traceback__))
        logger.error_box(
            f"Workflow Halted During {current_stage}",
            f"Config: {spec.config_id} | Error: {exc}\nArchival Console Log: {console_log_path}",
            [tb_tail],
        )
        sys.exit(1)
    finally:
        try:
            for _tf in out_root.rglob("*"):
                if _tf.is_file() and _tf.suffix.lower() in {".txt", ".json", ".log", ".md"}:
                    _raw_t = _tf.read_text(encoding="utf-8", errors="ignore")
                    _clean_t = sanitize_public_log_text(_raw_t)
                    if _clean_t != _raw_t:
                        _tf.write_text(_clean_t, encoding="utf-8")
        except Exception:
            pass
        (audit_dir / "cost_summary.json").write_text(json.dumps(ledger.summary(), indent=2))
        try:
            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
            lock_fh.close()
        except Exception:
            pass


if __name__ == "__main__":
    main()
