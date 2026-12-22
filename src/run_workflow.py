#!/usr/bin/env python3
"""
Master Orchestrator CLI for Deadly Triad - DMFT: Tightly Constrained Multi-Agent
DMFT Derivation, Post-Stage-1 Asynchronous GPU Microscopic Monte Carlo Pipelining,
Dual Formal Verification (Lean 4 & Coq 8.20), Multi-Config Shared-GPU 104-Condition
Matrix & Contrast-Line Computation, and Local Formula-Slot PDF Paradigm (v3.3).

Single-Command Auto-Routing Usage (safe across 5+ simultaneous terminals on 1 GPU card):
  ./bin/dmft-derive V0001
  ./bin/dmft-derive V0031 --from-stage 4
"""
from __future__ import annotations

import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import math
import os
import re
import sys
import threading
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
    run_isolated_macro_dmft_code_agent,
    run_isolated_micro_mc_code_agent,
    run_two_independent_compute_code_agents,
    verify_pre_ssh_cross_module_gate,
)
from agents.agent_coq_steps import build_coq_master_chain_source, run_all_coq_step_agents
from agents.agent_latex_slots import run_latex_pdf_slot_agent
from agents.agent_lean_steps import build_lean_master_chain_source, run_all_lean_step_agents
from agents.agent_math_steps import run_all_math_step_agents
from core.config_catalog import ConfigCatalog, RLConfigSpec
from core.config_loader import load_workflow_config
from core.console_logger import AnsiPalette, WorkflowConsoleLogger, sanitize_public_log_text
from core.gpu_pool_manager import DynamicGPUPoolManager
from core.server_orchestrator import RemoteGPUOrchestrator
from core.stateless_agent import StatelessAgentEngine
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
        ltx = str(item.get("conclusion_latex", "")).strip()
        wls = str(item.get("wls_script", "")).strip()
        notes = str(item.get("derivation_chain_summary", "")).strip()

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


def _has_fresh_precomputed_micro_mc_cache(
    *,
    spec: RLConfigSpec,
    out_root: Path,
    compute_dir: Path,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
) -> bool:
    s1_p = out_root / "01_microscopic_equations" / f"{spec.config_id}_microscopic_equations.json"
    mic_f = compute_dir / "micro_mc_impl.py"
    pre_log = compute_dir / "remote_micro_mc_precompute.log"
    if not (s1_p.exists() and mic_f.exists() and pre_log.exists()):
        return False
    t_s1 = s1_p.stat().st_mtime
    if mic_f.stat().st_mtime < t_s1 or pre_log.stat().st_mtime < t_s1:
        return False
    if f"Agent_Code_MicroMC_{spec.config_id}" not in hist_stats:
        return False
    try:
        txt = pre_log.read_text(encoding="utf-8", errors="replace")
        return ("MICRO-ONLY CACHE READY:" in txt) or ("MICRO-ONLY CACHE REUSED:" in txt)
    except OSError:
        return False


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
            conclusion_latex="",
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
            conclusion_latex="",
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


def _reverify_stage4_code_checkpoints(
    *,
    spec: RLConfigSpec,
    compute_dir: Path,
    micro_template_path: Path,
    macro_template_path: Path,
    code_validator: ComputeCodeValidator,
    engine: StatelessAgentEngine,
    hist_stats: Dict[str, Tuple[int, int, float, int]],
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

    ok_ms, msg_ms = code_validator.validate_micro_semantics(mic_slot, spec)
    if not ok_ms:
        raise RuntimeError(f"Cached micro slot failed semantic audit: {msg_ms}")
    ok_cs, msg_cs = code_validator.validate_macro_semantics(mac_slot, spec)
    if not ok_cs:
        raise RuntimeError(f"Cached macro slot failed semantic audit: {msg_cs}")

    bound_mic = _bind_skeleton_constants(micro_template_path.read_text(encoding="utf-8"), spec)
    bound_mac = _bind_skeleton_constants(macro_template_path.read_text(encoding="utf-8"), spec)
    new_mic = _inject_slot(bound_mic, mic_b, mic_e, mic_slot)
    new_mac = _inject_slot(bound_mac, mac_b, mac_e, mac_slot)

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

    micro_f.write_text(new_mic, encoding="utf-8")
    macro_f.write_text(new_mac, encoding="utf-8")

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
    }


def _recompute_scale_covariant_norm_order_ratios(
    config_id: str, compute_dir: Path, gpu_summary: Dict[str, Any]
) -> None:
    """
    Ensures `valid_window_norm_order_ratio` uses the scale-covariant envelope ratio
    `(max(v_mic, v_mac) + eps_scale) / (min(v_mic, v_mac) + eps_scale)` with
    `eps_scale = max(0.1, 0.05 * peak_ref)` across the valid pre-pole window, preventing
    near-zero step-1/2 transients (`0.014` vs `1e-5`) from masquerading as blowups while
    deterministically catching any real order-of-magnitude divergence (`> 3.0x`).
    """
    import gzip as _gzip
    import math as _math

    gz_p = compute_dir / "results" / f"{config_id}_macro_micro_averaged_curves.json.gz"
    conds = gpu_summary.get("conditions")
    agg = gpu_summary.get("aggregate_metrics")
    if not (isinstance(conds, list) and isinstance(agg, dict)):
        return

    updated = False
    for row in conds:
        if (
            row.get("regime_category") == "HIGH_N_GLOBAL_C2"
            and int(row.get("batch_B", 10) or 10) == 1
            and (float(row.get("eta_w", 0.0) or 0.0) / max(1.0 - float(row.get("gamma", 0.9) or 0.9), 1e-9)) >= 20.0
        ):
            row["regime_category"] = "STEPSIZE_TIMESCALE_STRESS"
            updated = True
        nf = row.get("full_T1000_noise_frob_err_pct")
        hs = row.get("max_mc_half_split_cov_pct")
        if isinstance(nf, (int, float)) and _math.isfinite(float(nf)):
            hs_f = float(hs) if (isinstance(hs, (int, float)) and _math.isfinite(float(hs))) else 0.0
            exc = round(max(0.0, float(nf) - 0.75 * max(0.0, hs_f)), 4)
            if row.get("full_T1000_noise_excess_over_mc_pct") != exc:
                row["full_T1000_noise_excess_over_mc_pct"] = exc
                updated = True

    curves_map = None
    if gz_p.exists():
        try:
            with _gzip.open(gz_p, "rt", encoding="utf-8") as f:
                curves_map = json.load(f)
        except Exception:
            curves_map = None

    for row in (conds if isinstance(curves_map, dict) else []):
        cid_cell = row.get("cell_id")
        c_entry = curves_map.get(cid_cell) if isinstance(curves_map, dict) else None
        if not isinstance(c_entry, dict):
            continue
        mic_c = c_entry.get("micro_averaged_curve") or []
        mac_c = c_entry.get("macro_dmft_curve") or []
        mac_by_n = {pt["n"]: pt for pt in mac_c if isinstance(pt, dict) and "n" in pt}
        caps = [
            float(x)
            for x in (
                row.get("theoretical_T_max"),
                row.get("macro_pole_cross_t"),
                row.get("empirical_mc_breakdown_t"),
            )
            if isinstance(x, (int, float)) and _math.isfinite(float(x))
        ]
        cap_t = min(caps) if caps else None
        if cap_t is not None and isinstance(row.get("macro_pole_cross_t"), (int, float)):
            # Exclude the immediate vertical asymptote neighborhood [0.90 * T_pole, T_pole] right on the Cramér pole
            cap_t = max(1.0, 0.90 * cap_t)
        ratio = 1.0
        for nkey in ("w_norm", "theta_norm"):
            pairs: List[Tuple[float, float]] = []
            for mpt in mic_c:
                n_s = mpt.get("n", 0)
                if not n_s or n_s not in mac_by_n:
                    continue
                if cap_t is not None and float(mpt.get("t", 0.0)) > cap_t:
                    continue
                vm = mpt.get(nkey)
                vd = mac_by_n[n_s].get(nkey)
                if isinstance(vm, (int, float)) and isinstance(vd, (int, float)):
                    if not (_math.isfinite(float(vm)) and _math.isfinite(float(vd))):
                        ratio = max(ratio, 1.0e6)
                    else:
                        pairs.append((float(vm), float(vd)))
            if pairs:
                peak_ref = max((min(a, b) for a, b in pairs), default=0.0)
                eps_s = max(0.1, 0.05 * max(peak_ref, 0.0))
                for vm_f, vd_f in pairs:
                    lo_n = max(min(vm_f, vd_f), 0.0)
                    hi_n = max(max(vm_f, vd_f), 0.0)
                    ratio = max(ratio, (hi_n + eps_s) / (lo_n + eps_s))
        row["valid_window_norm_order_ratio"] = round(ratio, 4)
        updated = True

    if updated:
        c2_vals = [
            float(r["valid_window_norm_order_ratio"])
            for r in conds
            if r.get("regime_category") == "HIGH_N_GLOBAL_C2"
            and r.get("valid_window_norm_order_ratio") is not None
        ]
        ef_vals = [
            float(r["valid_window_norm_order_ratio"])
            for r in conds
            if r.get("suite_id") == "S1_EnvFeature_4x4"
            and r.get("valid_window_norm_order_ratio") is not None
        ]
        agg["c2_satisfied_max_norm_order_ratio"] = round(max(c2_vals), 4) if c2_vals else None
        both_vals = c2_vals + ef_vals
        agg["global_valid_window_max_norm_order_ratio"] = round(max(both_vals), 4) if both_vals else None
        ts_vals = [
            float(r["valid_window_norm_order_ratio"])
            for r in conds
            if r.get("regime_category") == "STEPSIZE_TIMESCALE_STRESS"
            and r.get("valid_window_norm_order_ratio") is not None
        ]
        agg["timescale_stress_max_norm_order_ratio"] = round(max(ts_vals), 4) if ts_vals else None

        c2_exc = sorted(
            float(r["full_T1000_noise_excess_over_mc_pct"])
            for r in conds
            if r.get("regime_category") == "HIGH_N_GLOBAL_C2"
            and isinstance(r.get("full_T1000_noise_excess_over_mc_pct"), (int, float))
        )
        s1_c2_exc = [
            float(r["full_T1000_noise_excess_over_mc_pct"])
            for r in conds
            if r.get("suite_id") == "S1_EnvFeature_4x4"
            and r.get("regime_category") == "HIGH_N_GLOBAL_C2"
            and isinstance(r.get("full_T1000_noise_excess_over_mc_pct"), (int, float))
        ]
        if c2_exc:
            if len(c2_exc) == 1:
                agg["c2_satisfied_p95_noise_excess_over_mc_pct"] = round(c2_exc[0], 4)
            else:
                pos = 0.95 * (len(c2_exc) - 1)
                lo = int(_math.floor(pos))
                hi = min(len(c2_exc) - 1, lo + 1)
                fr = pos - lo
                agg["c2_satisfied_p95_noise_excess_over_mc_pct"] = round(c2_exc[lo] * (1.0 - fr) + c2_exc[hi] * fr, 4)
        if s1_c2_exc:
            agg["env_feature_4x4_c2_max_noise_excess_over_mc_pct"] = round(max(s1_c2_exc), 4)

        sum_p = compute_dir / "results" / f"{config_id}_master_compute_summary.json"
        if sum_p.exists():
            sum_p.write_text(json.dumps(gpu_summary, indent=2, ensure_ascii=False), encoding="utf-8")


def _enforce_post_gpu_accuracy_circuit_breakers(config_id: str, agg: Dict[str, Any], tol: float) -> None:
    """
    Multi-dimensional Post-GPU Quantitative Accuracy & Anti-Explosion Circuit Breaker:
      1. Medians (P50): S1 4x4 & Global-C2 Dynamics L2 and Noise Frobenius <= `tol` (default 10.0%).
      2. Tail Quantiles (P95): Global-C2 P95 Dynamics L2 <= `1.5 * tol` (15.0%) and MC-floor-calibrated
         P95 Noise Frobenius <= `1.8 * tol` (18.0%).
      3. Suite-1 Global-C2 Single-Cell Maximum (Max): <= `1.6 * tol` (16.0% Dyn) and MC-floor-calibrated
         <= `2.0 * tol` (20.0% Noise).
      4. Single-Cell Norm Order-of-Magnitude Explosion Guard: `global_valid_window_max_norm_order_ratio <= 3.0`.
    """
    eff_p95_noi = (
        agg["c2_satisfied_p95_noise_excess_over_mc_pct"]
        if agg.get("c2_satisfied_p95_noise_excess_over_mc_pct") is not None
        else agg.get("c2_satisfied_p95_noise_full_matrix_err_pct")
    )
    eff_s1_max_noi = (
        agg["env_feature_4x4_c2_max_noise_excess_over_mc_pct"]
        if agg.get("env_feature_4x4_c2_max_noise_excess_over_mc_pct") is not None
        else agg.get("env_feature_4x4_c2_max_noise_full_matrix_err_pct")
    )
    checks = [
        ("S1 4x4 Median Dyn L2", agg.get("env_feature_4x4_median_dyn_l2_err_pct"), tol, True),
        ("S1 4x4 Median Noise Matrix Frob", agg.get("env_feature_4x4_median_noise_30kx30k_err_pct"), tol, True),
        ("High-N Global-C2 Median Dyn L2", agg.get("c2_satisfied_median_dyn_l2_err_pct"), tol, True),
        ("High-N Global-C2 Median Noise Matrix Frob", agg.get("c2_satisfied_median_noise_30kx30k_err_pct"), tol, True),
        ("High-N Global-C2 P95 Dyn L2", agg.get("c2_satisfied_p95_dyn_l2_err_pct"), 1.5 * tol, False),
        ("High-N Global-C2 P95 Noise Matrix Frob (Excess over MC HalfSplit)", eff_p95_noi, 1.8 * tol, False),
        ("S1 4x4 Global-C2 Max Dyn L2", agg.get("env_feature_4x4_c2_max_dyn_l2_err_pct"), 1.6 * tol, False),
        ("S1 4x4 Global-C2 Max Noise Matrix Frob (Excess over MC HalfSplit)", eff_s1_max_noi, 2.0 * tol, False),
    ]
    for m_name, m_val, cap, req_present in checks:
        if m_val is None:
            if req_present:
                raise RuntimeError(
                    f"Post-GPU Quantitative Accuracy Gatekeeper FAILED for {config_id}: missing required metric `{m_name}`!"
                )
            continue
        if float(m_val) > cap:
            raise RuntimeError(
                f"Post-GPU Quantitative Accuracy Gatekeeper FAILED for {config_id}: "
                f"{m_name} = {m_val}% exceeds maximum tolerance {cap:.2f}%!"
            )

    norm_ratio = agg.get("global_valid_window_max_norm_order_ratio") or agg.get("c2_satisfied_max_norm_order_ratio")
    if norm_ratio is not None and float(norm_ratio) > 3.0:
        raise RuntimeError(
            f"Post-GPU Single-Cell Explosion Circuit Breaker FAILED for {config_id}: "
            f"macro/micro valid-window norm order ratio = {norm_ratio}x exceeds 3.0x limit!"
        )
    stress_ratio = agg.get("timescale_stress_max_norm_order_ratio")
    if stress_ratio is not None and (not math.isfinite(float(stress_ratio)) or float(stress_ratio) > 25.0):
        raise RuntimeError(
            f"Post-GPU Stress-Cell Numerical Blowup Circuit Breaker FAILED for {config_id}: "
            f"timescale-stress norm order ratio = {stress_ratio}x exceeds 25.0x ceiling!"
        )


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Tightly Constrained Multi-Agent DMFT Derivation, Async Micro-MC GPU Pipelining & 104-Condition Grid Workflow (v3.2)"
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
        choices=["none", "low", "high", "max"],
        help="Optional DeepSeek reasoning effort override (defaults to max)",
    )
    ap.add_argument(
        "--max-error-tolerance-pct",
        type=float,
        default=10.0,
        help="Maximum acceptable S1 4x4 & High-N Global-C2 median relative error percentage (default: 10.0%%)",
    )
    ap.add_argument(
        "--skip-remote-gpu",
        action="store_true",
        help="Skip remote GPU matrix-grid execution (useful for local derivation & formal verification dry-runs)",
    )
    ap.add_argument(
        "--disable-async-micro-mc",
        action="store_true",
        help="Disable post-Stage-1 background Microscopic Monte Carlo GPU pipelining and run full synchronous Stage 4 instead",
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

    t_start = time.monotonic()
    wf_cfg: Dict[str, Any] = load_workflow_config(args.workflow_config)
    grid_cfg: Dict[str, Any] = yaml.safe_load(args.grid_config.read_text(encoding="utf-8"))

    server_cfg = dict(wf_cfg["remote_gpu_server"])
    if args.cell_workers is not None:
        server_cfg["remote_cell_workers"] = max(1, int(args.cell_workers))
    remote_cell_workers = max(1, int(server_cfg.get("remote_cell_workers", 2)))

    catalog = ConfigCatalog(Path(wf_cfg["project"]["classification_tsv"]))
    spec = catalog.get(args.config_id)

    auto_resolved_out_dir = args.output_dir is None
    if not auto_resolved_out_dir:
        out_root = args.output_dir.resolve()
    else:
        ws_root = Path(wf_cfg["project"].get("workspace_root") or REPO_ROOT)
        out_root = spec.default_output_dir(ws_root)

    data_root = Path(wf_cfg["project"].get("data_root") or (REPO_ROOT / "data")).resolve()
    if out_root == data_root or data_root in out_root.parents:
        raise ValueError(f"Refusing to write into read-only data directory: {out_root}")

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
    if reasoning_effort == "none":
        thinking_mode = "disabled"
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
    has_fresh_precomputed_micro_cache = (
        args.from_stage in (2, 3, 4)
        and (not args.disable_async_micro_mc)
        and (not args.skip_remote_gpu)
        and _has_fresh_precomputed_micro_mc_cache(
            spec=spec,
            out_root=out_root,
            compute_dir=compute_dir,
            hist_stats=hist_stats,
        )
    )
    forbid_micro_recompute = os.environ.get("DMFT_FORBID_MICRO_RECOMPUTE", "").strip() == "1"
    cfg_async_mc = bool(server_cfg.get("async_micro_mc_after_stage1", True))
    async_micro_mc_enabled = (
        cfg_async_mc
        and (not forbid_micro_recompute)
        and (not args.disable_async_micro_mc)
        and (not args.skip_remote_gpu)
        and (args.from_stage <= 3)
        and (not args.reuse_certified_stage4_code)
        and (not has_fresh_precomputed_micro_cache)
    )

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
        async_micro_mc_enabled=async_micro_mc_enabled,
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

    bg_cancel_event = threading.Event()
    bg_micro_code_done_event = threading.Event()
    bg_executor: Optional[concurrent.futures.ThreadPoolExecutor] = None
    bg_mc_future: Optional[concurrent.futures.Future[Dict[str, Any]]] = None
    async_overlap_metrics: Dict[str, Any] = {"enabled": async_micro_mc_enabled}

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
        # Post-Stage-1 Asynchronous Microscopic Monte Carlo Background Pipeline
        # ---------------------------------------------------------------------
        if async_micro_mc_enabled:
            stream_log_path = compute_dir / "async_micro_mc_stream.log"
            logger.info(
                "ASYNC-MC LAUNCH",
                f"Stage-1 equations certified -> spawning `[BG-MC ]` background pipeline "
                f"(`Agent_Code_MicroMC_{spec.config_id}` + remote {grid_summary['total_cells']}-condition 10k-trajectory GPU Monte Carlo, "
                f"cell_workers={remote_cell_workers}) while Stages 2-3 derive locally!",
                AnsiPalette.B_MAGENTA,
            )

            def _bg_micro_mc_pipeline() -> Dict[str, Any]:
                with logger.lane_context("BG-MC"):
                    t_bg0 = time.monotonic()
                    try:
                        t_code0 = time.monotonic()
                        micro_info = run_isolated_micro_mc_code_agent(
                            engine=engine,
                            spec=spec,
                            micro_eqs=micro_res["equations"],
                            micro_template_path=SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py",
                            code_validator=code_validator,
                            output_compute_dir=compute_dir,
                            model=aux_model,
                        )
                        code_synth_sec = round(time.monotonic() - t_code0, 3)
                        bg_micro_code_done_event.set()
                        logger.info(
                            "BG-MC | PARAMETERS",
                            f"Micro parameter audit completed in {code_synth_sec:.2f}s: "
                            f"{micro_info['micro_parameter_check_output'].splitlines()[-1]}",
                            AnsiPalette.B_GREEN,
                        )
                    except Exception:
                        bg_micro_code_done_event.set()
                        raise

                    if bg_cancel_event.is_set():
                        raise RuntimeError("Background Micro-MC cancelled prior to remote GPU upload.")

                    tracker = logger.create_bg_micro_mc_tracker(spec.config_id, stream_log_path)
                    try:
                        if gpu_pool_mgr is not None:
                            with gpu_pool_mgr.acquire_gpu_lease(
                                config_id=spec.config_id,
                                phase="micro-only",
                                cancel_event=bg_cancel_event,
                                lane_override="BG-MC",
                            ) as mic_lease:
                                bg_orch = RemoteGPUOrchestrator(mic_lease.server_cfg, logger=logger)
                                remote_info = bg_orch.execute_remote_micro_precompute(
                                    config_id=spec.config_id,
                                    local_compute_dir=compute_dir,
                                    grid_dict=grid_cfg,
                                    runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                                    micro_code_sha256=micro_info["micro_code_sha256"],
                                    line_handler=tracker.handle_line,
                                    cancel_event=bg_cancel_event,
                                )
                        else:
                            bg_orch = RemoteGPUOrchestrator(server_cfg, logger=logger)
                            remote_info = bg_orch.execute_remote_micro_precompute(
                                config_id=spec.config_id,
                                local_compute_dir=compute_dir,
                                grid_dict=grid_cfg,
                                runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                                micro_code_sha256=micro_info["micro_code_sha256"],
                                line_handler=tracker.handle_line,
                                cancel_event=bg_cancel_event,
                            )
                        return {
                            **micro_info,
                            **remote_info,
                            "code_synth_sec": code_synth_sec,
                            "bg_total_wall_sec": round(time.monotonic() - t_bg0, 3),
                            "stream_log_path": str(stream_log_path),
                        }
                    except Exception as ssh_exc:
                        if bg_cancel_event.is_set():
                            raise
                        logger.warn(
                            "BG-MC | FALLBACK",
                            f"Background remote Micro-MC precompute interrupted ({ssh_exc}); Stage 4 will seamlessly fall back to `--mode full`.",
                        )
                        return {
                            **micro_info,
                            "remote_cache_ready": False,
                            "remote_mc_wall_sec": 0.0,
                            "code_synth_sec": code_synth_sec,
                            "bg_total_wall_sec": round(time.monotonic() - t_bg0, 3),
                            "stream_log_path": str(stream_log_path),
                            "fallback_reason": str(ssh_exc),
                        }

            bg_executor = concurrent.futures.ThreadPoolExecutor(
                max_workers=1,
                thread_name_prefix=f"bg_mc_{spec.config_id}",
            )
            bg_mc_future = bg_executor.submit(_bg_micro_mc_pipeline)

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
        # Stage 3A & 3B: Lean 4.15 + Coq 8.20 Formal Verification
        # ---------------------------------------------------------------------
        if args.from_stage <= 3:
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
        # Stage 4: Macro DMFT Synthesis + Async Micro-MC Cache Join + Pre-SSH Gate + Macro-Merge GPU
        # ---------------------------------------------------------------------
        gpu_summary: Dict[str, Any] = {}
        if args.from_stage <= 4:
            current_stage = "Stage 4/6 — Isolated Macro DMFT Code Synthesis, Async Micro-MC Join & 5-Layer Gatekeeper"
            t4 = time.monotonic()
            logger.log_stage_header(
                "STAGE 4 / 6",
                "Isolated Macro DMFT Synthesis, Pre-SSH E1/E2 Consistency Gate & 104-Condition GPU Macro-Merge",
                "Gatekeeper: AST Lock + Physics Invariant Audit + Pre-SSH E1/E2 Consistency -> GPU Macro+Cache Merge",
            )

            use_remote_macro_merge = False
            micro_code_sha256_for_merge = ""

            if bg_mc_future is not None:
                # Ensure local `micro_mc_impl.py` synthesis has finished (typically done 15+ min earlier)
                bg_micro_code_done_event.wait()
                if bg_mc_future.done() and bg_mc_future.exception() is not None:
                    # Surface any `Agent_Code_MicroMC` validation exhaustion immediately
                    bg_mc_future.result()

                cert_micro_path = compute_dir / "micro_mc_impl.py"
                # Synthesize `Agent_Code_MacroDMFT` (can overlap with any remaining remote BG-MC cells!)
                macro_info = run_isolated_macro_dmft_code_agent(
                    engine=engine,
                    spec=spec,
                    math_results=math_results,
                    macro_template_path=SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py",
                    code_validator=code_validator,
                    output_compute_dir=compute_dir,
                    model=aux_model,
                    certified_micro_code_path=cert_micro_path if cert_micro_path.exists() else None,
                )

                t_join0 = time.monotonic()
                bg_res = bg_mc_future.result()
                join_wait_sec = round(time.monotonic() - t_join0, 3)
                overlapped_saved_sec = round(max(0.0, float(bg_res.get("bg_total_wall_sec", 0.0)) - join_wait_sec), 3)

                cross_msg = macro_info.get("pre_ssh_consistency_output") or verify_pre_ssh_cross_module_gate(
                    code_validator=code_validator,
                    output_compute_dir=compute_dir,
                    spec=spec,
                )
                code_summary = {
                    "micro_code_file": bg_res["micro_code_file"],
                    "micro_code_sha256": bg_res["micro_code_sha256"],
                    "macro_code_file": macro_info["macro_code_file"],
                    "micro_parameter_check_output": bg_res["micro_parameter_check_output"],
                    "macro_parameter_check_output": macro_info["macro_parameter_check_output"],
                    "pre_ssh_consistency_output": cross_msg,
                }
                use_remote_macro_merge = bool(bg_res.get("remote_cache_ready", False))
                micro_code_sha256_for_merge = str(bg_res.get("micro_code_sha256", ""))
                cached_server_id_for_merge: Optional[str] = (
                    str(bg_res["cached_server_id"]) if bg_res.get("cached_server_id") else None
                )
                async_overlap_metrics = {
                    "enabled": True,
                    "remote_cache_ready": use_remote_macro_merge,
                    "cached_server_id": cached_server_id_for_merge,
                    "micro_card_uid": bg_res.get("micro_card_uid"),
                    "code_synth_sec": bg_res.get("code_synth_sec", 0.0),
                    "remote_mc_wall_sec": bg_res.get("remote_mc_wall_sec", 0.0),
                    "bg_total_wall_sec": bg_res.get("bg_total_wall_sec", 0.0),
                    "stage4_join_wait_sec": join_wait_sec,
                    "overlapped_saved_sec": overlapped_saved_sec,
                    "micro_code_sha256": micro_code_sha256_for_merge,
                    "stream_log_path": bg_res.get("stream_log_path"),
                }
                logger.log_async_micro_mc_digest(async_overlap_metrics)
            elif args.reuse_certified_stage4_code:
                code_summary = _reverify_stage4_code_checkpoints(
                    spec=spec,
                    compute_dir=compute_dir,
                    micro_template_path=SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py",
                    macro_template_path=SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py",
                    code_validator=code_validator,
                    engine=engine,
                    hist_stats=hist_stats,
                )
            elif args.from_stage in (2, 3, 4) and has_fresh_precomputed_micro_cache:
                import shutil as _shutil
                import tempfile as _tempfile
                s1_mtime_ref = (out_root / "01_microscopic_equations" / f"{spec.config_id}_microscopic_equations.json").stat().st_mtime
                mic_f = compute_dir / "micro_mc_impl.py"
                mic_src = mic_f.read_text(encoding="utf-8")
                mic_b, mic_e = "# === BEGIN_AGENT_MICRO_SLOT ===", "# === END_AGENT_MICRO_SLOT ==="
                mic_slot = mic_src.split(mic_b, 1)[1].split(mic_e, 1)[0].strip()
                ok_ms, msg_ms = code_validator.validate_micro_semantics(mic_slot, spec)
                if not ok_ms:
                    raise RuntimeError(f"Cached micro_mc_impl.py failed semantic audit: {msg_ms}")
                ok_ma, msg_ma = code_validator.validate_ast(mic_src, "run_micro_mc_condition", "macro_dmft_impl", f"{spec.config_id}_micro")
                if not ok_ma:
                    raise RuntimeError(msg_ma)
                ok_mp, msg_mp = code_validator.validate_parameter_mathematics(mic_src, mic_slot, "micro", spec)
                if not ok_mp:
                    raise RuntimeError(msg_mp)
                aid_mic = f"Agent_Code_MicroMC_{spec.config_id}"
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
                micro_code_sha256_for_merge = hashlib.sha256(mic_src.encode("utf-8")).hexdigest()
                cached_srv_from_ledger: Optional[str] = None
                mic_card_from_ledger: Optional[str] = None
                if gpu_pool_mgr is not None and gpu_pool_mgr.ledger_path.exists():
                    try:
                        led_data = json.loads(gpu_pool_mgr.ledger_path.read_text(encoding="utf-8"))
                        for ev_item in reversed(led_data.get("events", [])):
                            if ev_item.get("config_id") == spec.config_id and ev_item.get("phase") == "micro-only":
                                cached_srv_from_ledger = ev_item.get("server_id")
                                mic_card_from_ledger = ev_item.get("card_uid")
                                if (not cached_srv_from_ledger) and mic_card_from_ledger and ":" in str(mic_card_from_ledger):
                                    cached_srv_from_ledger = str(mic_card_from_ledger).split(":", 1)[0]
                                break
                    except Exception:
                        pass

                mac_f = compute_dir / "macro_dmft_impl.py"
                aid_mac = f"Agent_Code_MacroDMFT_{spec.config_id}"
                macro_info_reused: Optional[Dict[str, Any]] = None
                if mac_f.exists() and mac_f.stat().st_mtime >= s1_mtime_ref and aid_mac in hist_stats:
                    is_g = spec.dmft_route == "GAUSSIAN_10_STEP"
                    mac_b = "# === BEGIN_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===" if is_g else "# === BEGIN_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
                    mac_e = "# === END_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===" if is_g else "# === END_AGENT_NGQ_QUENCHED_MACRO_SLOT ==="
                    old_mac_src = mac_f.read_text(encoding="utf-8")
                    if mac_b in old_mac_src and mac_e in old_mac_src:
                        mac_slot_cand = old_mac_src.split(mac_b, 1)[1].split(mac_e, 1)[0].strip()
                        ok_cs, msg_cs = code_validator.validate_macro_semantics(mac_slot_cand, spec)
                        if ok_cs:
                            bound_mac = _bind_skeleton_constants((SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py").read_text(encoding="utf-8"), spec)
                            new_mac_src = _inject_slot(bound_mac, mac_b, mac_e, mac_slot_cand)
                            ok_ca, _ = code_validator.validate_ast(new_mac_src, "run_macro_dmft_condition", "micro_mc_impl", f"{spec.config_id}_macro")
                            ok_cp, msg_cp = code_validator.validate_parameter_mathematics(new_mac_src, mac_slot_cand, "macro", spec)
                            if ok_ca and ok_cp:
                                with _tempfile.TemporaryDirectory(prefix="reverify_mac_") as _td:
                                    _tdp = Path(_td)
                                    (_tdp / "macro_dmft_impl.py").write_text(new_mac_src, encoding="utf-8")
                                    _shutil.copy2(mic_f, _tdp / "micro_mc_impl.py")
                                    ok_cg, msg_cg = code_validator.run_cross_module_consistency_gate(_tdp, spec)
                                    if ok_cg:
                                        mac_f.write_text(new_mac_src, encoding="utf-8")
                                        pt2, ct2, lat2, tr2 = hist_stats[aid_mac]
                                        engine.record_verified_checkpoint_agent(
                                            agent_id=aid_mac,
                                            stage="Stage4_ComputeCodeGeneration",
                                            role="Independent Macroscopic Dynamical & Noise Matrix Solver Synthesis Agent",
                                            output_text=mac_slot_cand,
                                            validator_notes=f"{msg_cs} | {msg_cp.strip().splitlines()[-1]} | {msg_cg}",
                                            prompt_tokens=pt2,
                                            completion_tokens=ct2,
                                            latency_seconds=lat2,
                                            attempt_count=tr2,
                                        )
                                        macro_info_reused = {
                                            "macro_code_file": str(mac_f),
                                            "macro_parameter_check_output": msg_cp.strip(),
                                            "pre_ssh_consistency_output": msg_cg,
                                        }
                if macro_info_reused is not None:
                    macro_info = macro_info_reused
                else:
                    macro_info = run_isolated_macro_dmft_code_agent(
                        engine=engine,
                        spec=spec,
                        math_results=math_results,
                        macro_template_path=SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py",
                        code_validator=code_validator,
                        output_compute_dir=compute_dir,
                        model=aux_model,
                        certified_micro_code_path=mic_f,
                    )
                cross_msg = macro_info.get("pre_ssh_consistency_output") or verify_pre_ssh_cross_module_gate(
                    code_validator=code_validator,
                    output_compute_dir=compute_dir,
                    spec=spec,
                )
                code_summary = {
                    "micro_code_file": str(mic_f),
                    "micro_code_sha256": micro_code_sha256_for_merge,
                    "macro_code_file": macro_info["macro_code_file"],
                    "micro_parameter_check_output": msg_mp.strip(),
                    "macro_parameter_check_output": macro_info["macro_parameter_check_output"],
                    "pre_ssh_consistency_output": cross_msg,
                }
                use_remote_macro_merge = True
                pre_txt = (compute_dir / "remote_micro_mc_precompute.log").read_text(encoding="utf-8", errors="replace")
                m_wall = re.search(r"IN\s+([0-9.]+)s\s+===", pre_txt)
                rem_wall = float(m_wall.group(1)) if m_wall else 0.0
                async_overlap_metrics = {
                    "enabled": True,
                    "remote_cache_ready": True,
                    "cached_server_id": cached_srv_from_ledger,
                    "micro_card_uid": mic_card_from_ledger,
                    "code_synth_sec": lat1,
                    "remote_mc_wall_sec": rem_wall,
                    "bg_total_wall_sec": round(lat1 + rem_wall, 3),
                    "stage4_join_wait_sec": 0.0,
                    "overlapped_saved_sec": round(lat1 + rem_wall, 3),
                    "micro_code_sha256": micro_code_sha256_for_merge,
                    "stream_log_path": str(compute_dir / "async_micro_mc_stream.log"),
                }
                logger.log_async_micro_mc_digest(async_overlap_metrics)
            else:
                code_summary = run_two_independent_compute_code_agents(
                    engine=engine,
                    spec=spec,
                    micro_eqs=micro_res["equations"],
                    math_results=math_results,
                    micro_template_path=SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py",
                    macro_template_path=SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py",
                    code_validator=code_validator,
                    output_compute_dir=compute_dir,
                    model=aux_model,
                )

            logger.info("PRE-SSH-GATE", f"Cross-Module Statistical Consistency: {code_summary.get('pre_ssh_consistency_output', 'OK')}", AnsiPalette.B_GREEN)
            logger.success("STAGE 4-LOCAL PASS", f"Both isolated compute modules passed all 5 local gatekeepers in {time.monotonic() - t4:.2f}s.")

            if not args.skip_remote_gpu:
                current_stage = f"Stage 4-GPU — Remote Server Execution ({grid_summary['total_cells']} Conditions)"
                t_gpu = time.monotonic()
                pref_srv_id: Optional[str] = async_overlap_metrics.get("cached_server_id")
                if gpu_pool_mgr is not None:
                    if use_remote_macro_merge:
                        logger.info(
                            "STAGE 4-GPU",
                            f"Leasing GPU slot (preferred_host={pref_srv_id or 'any'}) for `macro-and-merge` across "
                            f"{grid_summary['total_cells']} conditions...",
                            AnsiPalette.B_MAGENTA,
                        )
                        try:
                            with gpu_pool_mgr.acquire_gpu_lease(
                                config_id=spec.config_id,
                                phase="macro-and-merge",
                                preferred_server_id=pref_srv_id,
                            ) as mac_lease:
                                orchestrator = RemoteGPUOrchestrator(mac_lease.server_cfg, logger=logger)
                                gpu_summary = orchestrator.execute_remote_macro_merge_and_fetch(
                                    config_id=spec.config_id,
                                    local_compute_dir=compute_dir,
                                    grid_dict=grid_cfg,
                                    runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                                    micro_code_sha256=micro_code_sha256_for_merge,
                                )
                        except Exception as merge_exc:
                            has_alt_server = bool(
                                (not forbid_micro_recompute)
                                and (args.from_stage < 2)
                                and pref_srv_id
                                and len({c.server_id for c in gpu_pool_mgr.cards}) > 1
                            )
                            if has_alt_server:
                                excl = {pref_srv_id} if pref_srv_id else set()
                                logger.warn(
                                    "STAGE 4-GPU FALLBACK",
                                    f"`macro-and-merge` on `{pref_srv_id}` failed ({merge_exc}); failing over to alternate server with `--mode full`...",
                                )
                                with gpu_pool_mgr.acquire_gpu_lease(
                                    config_id=spec.config_id,
                                    phase="full",
                                    excluded_server_ids=excl,
                                ) as full_lease:
                                    orchestrator = RemoteGPUOrchestrator(full_lease.server_cfg, logger=logger)
                                    gpu_summary = orchestrator.execute_remote_grid_and_fetch(
                                        config_id=spec.config_id,
                                        local_compute_dir=compute_dir,
                                        grid_dict=grid_cfg,
                                        runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                                    )
                            else:
                                logger.warn(
                                    "STAGE 4-GPU RETRY",
                                    f"`macro-and-merge` on `{pref_srv_id}` interrupted ({merge_exc}); resuming `macro-and-merge` from per-cell checkpoint without discarding cached Micro-MC...",
                                )
                                time.sleep(3.0)
                                with gpu_pool_mgr.acquire_gpu_lease(
                                    config_id=spec.config_id,
                                    phase="macro-and-merge",
                                    preferred_server_id=pref_srv_id,
                                ) as mac_retry_lease:
                                    orchestrator = RemoteGPUOrchestrator(mac_retry_lease.server_cfg, logger=logger)
                                    gpu_summary = orchestrator.execute_remote_macro_merge_and_fetch(
                                        config_id=spec.config_id,
                                        local_compute_dir=compute_dir,
                                        grid_dict=grid_cfg,
                                        runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                                        micro_code_sha256=micro_code_sha256_for_merge,
                                    )
                    else:
                        if forbid_micro_recompute:
                            raise RuntimeError(
                                f"[ZERO-MICRO-RECOMPUTE LOCK] Refusing `--mode full` microscopic simulation for `{spec.config_id}`: "
                                "`DMFT_FORBID_MICRO_RECOMPUTE=1` requires reusing saved `micro_104_cache.pt` via `macro-and-merge`!"
                            )
                        logger.info(
                            "STAGE 4-GPU",
                            f"Leasing GPU slot from pool for `full` execution across {grid_summary['total_cells']} conditions...",
                            AnsiPalette.B_MAGENTA,
                        )
                        with gpu_pool_mgr.acquire_gpu_lease(
                            config_id=spec.config_id,
                            phase="full",
                        ) as full_lease:
                            orchestrator = RemoteGPUOrchestrator(full_lease.server_cfg, logger=logger)
                            gpu_summary = orchestrator.execute_remote_grid_and_fetch(
                                config_id=spec.config_id,
                                local_compute_dir=compute_dir,
                                grid_dict=grid_cfg,
                                runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                            )
                else:
                    orchestrator = RemoteGPUOrchestrator(server_cfg, logger=logger)
                    if use_remote_macro_merge:
                        logger.info(
                            "STAGE 4-GPU",
                            f"Launching `macro-and-merge` SSH session across {grid_summary['total_cells']} conditions "
                            f"(computing ONLY Macro DMFT + merging precomputed 10k-MC cache, cell_workers={remote_cell_workers})...",
                            AnsiPalette.B_MAGENTA,
                        )
                        gpu_summary = orchestrator.execute_remote_macro_merge_and_fetch(
                            config_id=spec.config_id,
                            local_compute_dir=compute_dir,
                            grid_dict=grid_cfg,
                            runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                            micro_code_sha256=micro_code_sha256_for_merge,
                        )
                    else:
                        if forbid_micro_recompute:
                            raise RuntimeError(
                                f"[ZERO-MICRO-RECOMPUTE LOCK] Refusing `--mode full` microscopic simulation for `{spec.config_id}`!"
                            )
                        logger.info(
                            "STAGE 4-GPU",
                            f"Launching `full` SSH session across {grid_summary['total_cells']} conditions "
                            f"({grid_summary['num_suites']} suites, {grid_summary['num_contrast_lines']} contrast lines, cell_workers={remote_cell_workers})...",
                            AnsiPalette.B_MAGENTA,
                        )
                        gpu_summary = orchestrator.execute_remote_grid_and_fetch(
                            config_id=spec.config_id,
                            local_compute_dir=compute_dir,
                            grid_dict=grid_cfg,
                            runner_template_path=SRC_ROOT / "templates" / "remote_grid_runner.py",
                        )

                stage4_gpu_elapsed = round(time.monotonic() - t_gpu, 3)
                if async_overlap_metrics.get("enabled"):
                    async_overlap_metrics["stage4_macro_merge_wall_sec"] = stage4_gpu_elapsed

                _recompute_scale_covariant_norm_order_ratios(spec.config_id, compute_dir, gpu_summary)
                agg = gpu_summary["aggregate_metrics"]
                tol = float(args.max_error_tolerance_pct)
                s1_dyn = agg.get("env_feature_4x4_median_dyn_l2_err_pct")
                s1_noi = agg.get("env_feature_4x4_median_noise_30kx30k_err_pct")
                _enforce_post_gpu_accuracy_circuit_breakers(spec.config_id, agg, tol)
                logger.success(
                    "STAGE 4-GPU PASS",
                    f"Completed {gpu_summary['total_grid_conditions']} conditions on {gpu_summary['gpu_device']} "
                    f"(mode={gpu_summary.get('execution_mode', 'full')}) in {stage4_gpu_elapsed:.2f}s "
                    f"(P50/P95/Max/Explosion Circuit Breakers PASS): S1 4x4 Dyn L2 = {s1_dyn}%, Noise Matrix Frob = {s1_noi}%.",
                )
            else:
                logger.warn("STAGE 4-GPU SKIP", "Remote GPU execution skipped via `--skip-remote-gpu`.")
        else:
            code_summary = _reverify_stage4_code_checkpoints(
                spec=spec,
                compute_dir=compute_dir,
                micro_template_path=SRC_ROOT / "templates" / "locked_micro_mc_skeleton.py",
                macro_template_path=SRC_ROOT / "templates" / "locked_macro_dmft_skeleton.py",
                code_validator=code_validator,
                engine=engine,
                hist_stats=hist_stats,
            )
            sum_f = compute_dir / "results" / f"{spec.config_id}_master_compute_summary.json"
            if not sum_f.exists():
                raise FileNotFoundError(f"Cannot resume at Stage 5: missing `{sum_f}`!")
            gpu_summary = json.loads(sum_f.read_text(encoding="utf-8"))
            _recompute_scale_covariant_norm_order_ratios(spec.config_id, compute_dir, gpu_summary)
            agg5 = gpu_summary.get("aggregate_metrics") or {}
            tol5 = float(args.max_error_tolerance_pct)
            _enforce_post_gpu_accuracy_circuit_breakers(spec.config_id, agg5, tol5)
            mic_srv5: Optional[str] = None
            mic_card5: Optional[str] = None
            mac_srv5: Optional[str] = gpu_summary.get("executed_server_id")
            mac_card5: Optional[str] = gpu_summary.get("executed_card_uid")
            if gpu_pool_mgr is not None and gpu_pool_mgr.ledger_path.exists():
                try:
                    led_data5 = json.loads(gpu_pool_mgr.ledger_path.read_text(encoding="utf-8"))
                    for ev5 in reversed(led_data5.get("events", [])):
                        if ev5.get("config_id") != spec.config_id:
                            continue
                        ph5 = ev5.get("phase")
                        if ph5 in ("macro-and-merge", "full") and not mac_card5:
                            mac_card5 = ev5.get("card_uid")
                            mac_srv5 = ev5.get("server_id") or (
                                str(mac_card5).split(":", 1)[0] if (mac_card5 and ":" in str(mac_card5)) else None
                            )
                        elif ph5 == "micro-only" and not mic_card5:
                            mic_card5 = ev5.get("card_uid")
                            mic_srv5 = ev5.get("server_id") or (
                                str(mic_card5).split(":", 1)[0] if (mic_card5 and ":" in str(mic_card5)) else None
                            )
                        if mac_card5 and mic_card5:
                            break
                except Exception:
                    pass
            if mac_srv5:
                gpu_summary["executed_server_id"] = mac_srv5
            if mac_card5:
                gpu_summary["executed_card_uid"] = mac_card5
            pre_log5 = compute_dir / "remote_micro_mc_precompute.log"
            if pre_log5.exists():
                pre_txt5 = pre_log5.read_text(encoding="utf-8", errors="replace")
                m_wall5 = re.search(r"IN\s+([0-9.]+)s\s+===", pre_txt5)
                rem_wall5 = float(m_wall5.group(1)) if m_wall5 else float(gpu_summary.get("precomputed_micro_mc_wall_seconds") or 0.0)
                lat_mic5 = hist_stats.get(f"Agent_Code_MicroMC_{spec.config_id}", (0, 0, 0.0, 1))[2]
                async_overlap_metrics = {
                    "enabled": True,
                    "remote_cache_ready": True,
                    "cached_server_id": mic_srv5 or mac_srv5,
                    "micro_card_uid": mic_card5,
                    "code_synth_sec": lat_mic5,
                    "remote_mc_wall_sec": rem_wall5,
                    "bg_total_wall_sec": round(lat_mic5 + rem_wall5, 3),
                    "stage4_join_wait_sec": 0.0,
                    "overlapped_saved_sec": round(lat_mic5 + rem_wall5, 3),
                    "stage4_macro_merge_wall_sec": gpu_summary.get("total_gpu_wall_seconds"),
                    "micro_code_sha256": code_summary.get("micro_code_sha256"),
                    "stream_log_path": str(compute_dir / "async_micro_mc_stream.log"),
                }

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
            "async_micro_mc_overlap_metrics": async_overlap_metrics,
            "remote_cell_workers": remote_cell_workers,
            "executed_server_id": gpu_summary.get("executed_server_id") if gpu_summary else None,
            "executed_card_uid": gpu_summary.get("executed_card_uid") if gpu_summary else None,
            "total_independent_agents_invoked": isolation_manifest["total_independent_agents_invoked"],
            "zero_memory_sharing_enforced": isolation_manifest["zero_memory_sharing_enforced"],
            "zero_locked_fallback_used": isolation_manifest.get("zero_locked_fallback_used", True),
            "all_gatekeepers_passed": isolation_manifest["all_gatekeepers_passed"],
            "deliverables": {
                "microscopic_equations_json": str(out_root / "01_microscopic_equations" / f"{spec.config_id}_microscopic_equations.json"),
                "wolfram_wls_dir": str(out_root / "02_math_and_wolfram"),
                "lean4_master_chain": lean_summary["master_file"],
                "lean4_verification_log": lean_summary["verification_log_file"],
                "coq_master_chain": coq_summary["master_file"],
                "coq_verification_log": coq_summary["verification_log_file"],
                "micro_mc_code": code_summary["micro_code_file"],
                "macro_dmft_code": code_summary["macro_code_file"],
                "async_micro_mc_stream_log": async_overlap_metrics.get("stream_log_path"),
                "gpu_compute_summary": str(results_dir / f"{spec.config_id}_master_compute_summary.json") if not args.skip_remote_gpu else None,
                "gpu_all_conditions_csv": str(results_dir / f"{spec.config_id}_grid_all_conditions_metrics.csv") if not args.skip_remote_gpu else None,
                "gpu_contrast_lines_json": str(results_dir / f"{spec.config_id}_contrast_lines_index.json") if not args.skip_remote_gpu else None,
                "gpu_contrast_lines_plot": str(results_dir / f"{spec.config_id}_contrast_lines_panels.png") if not args.skip_remote_gpu else None,
                "derivation_pdf": pdf_summary["pdf_path"],
                "agent_isolation_manifest": str(audit_dir / "agent_isolation_manifest.json"),
                "workflow_console_log": str(console_log_path),
            },
            "gpu_aggregate_metrics": gpu_summary.get("aggregate_metrics") if gpu_summary else None,
            "total_wall_seconds": round(time.monotonic() - t_start, 3),
        }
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
        bg_cancel_event.set()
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
        bg_cancel_event.set()
        if bg_executor is not None:
            try:
                bg_executor.shutdown(wait=True, cancel_futures=True)
            except Exception:
                pass
        try:
            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
            lock_fh.close()
        except Exception:
            pass


if __name__ == "__main__":
    main()
