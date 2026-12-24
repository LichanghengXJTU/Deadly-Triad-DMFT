#!/usr/bin/env python3
"""
Auto-Claiming Multi-Server / Multi-GPU Continuous Derivation & Computation Supervisor
(`src/dmft_pool_runner.py`, v3.3).

Capabilities:
  1. Remote GPU Cluster Provisioning & Hardware Verification (`--probe-only`):
     - Probes and configures all servers in the GPU pool (`PyTorch FP64 CUDA` + `matplotlib`),
       verifies every individual GPU card (`0 .. N_gpu - 1`), and exports
       `.cluster_state/gpu_pool_hardware_manifest.json`.
  2. Auto-Claiming Work-Stealing Continuous Execution (`--start V0001 --end V0032`):
     - Launches `K` concurrent isolated `run_workflow.py` configuration workers matched to the
       total GPU slot capacity of the cluster.
     - Local LLM multi-agent derivation & Lean 4 / Coq 8.20 formal verification run locally on
       the controller. Only the reviewed pair of implementations can obtain a GPU for a fresh grid.
     - As soon as any worker finishes one configuration (`Vxxxx`), it immediately claims the
       next unclaimed configuration (`Vyyyy`) from the shared work queue and continues until
       every GPU card has completed the target rounds / configuration range.
  3. Circuit-Breaker Safety Halt:
     - Verifies each job's exit code, agent isolation, result coverage and metric integrity.
       Macro-vs-micro errors are reported as data and never trigger retries or a halt.
     - Repeated hard failures trip the cluster breaker. Worker completion alone
       cannot sign a manual review.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import queue
import re
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

import yaml

SRC_ROOT = Path(__file__).resolve().parent
REPO_ROOT = SRC_ROOT.parent
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from core.config_catalog import ConfigCatalog, RLConfigSpec
from core.config_loader import load_workflow_config
from core.gpu_pool_manager import (
    DynamicGPUPoolManager,
    load_effective_pool_config,
    provision_and_probe_gpu_pool,
)


def _parse_cfg_num(cid: str) -> int:
    s = cid.strip().upper()
    if s.startswith("V"):
        s = s[1:]
    return int(s)


def _fmt_cfg_id(num: int) -> str:
    return f"V{int(num):04d}"


def _extract_latest_stage_from_log(log_path: Path) -> str:
    if not log_path.exists():
        return "starting"
    try:
        lines = log_path.read_text(encoding="utf-8", errors="replace").splitlines()[-260:]
        max_gpu_cell: Optional[Tuple[int, int]] = None
        gpu_tag = ""
        for line in reversed(lines):
            if max_gpu_cell is None and "[DERIVE]" in line:
                m_cell = re.search(r"\[(\d{3})/(\d{3})\]\s+S\d_", line)
                if m_cell:
                    max_gpu_cell = (int(m_cell.group(1)), int(m_cell.group(2)))
            if not gpu_tag and "[GPU-HEARTBEAT]" in line:
                m_hb = re.search(r":(gpu\d+)`\s+active\s+for\s+\S+\s+\[([^\]]+)\]", line)
                if m_hb:
                    mode_short = "merge" if "merge" in m_hb.group(2) else m_hb.group(2)
                    gpu_tag = f" {m_hb.group(1)},{mode_short}"
            for marker in (
                "WORKFLOW COMPLETED",
                "STAGE 5 PASS",
                "STAGE 5 / 6",
                "STAGE 4-GPU PASS",
            ):
                if marker in line:
                    return marker
            if "STAGE 4-GPU" in line or max_gpu_cell is not None:
                if max_gpu_cell is not None:
                    return f"STAGE 4-GPU [{max_gpu_cell[0]:03d}/{max_gpu_cell[1]:03d}]{gpu_tag}"
                return f"STAGE 4-GPU{gpu_tag}"
            for marker in (
                "STAGE 4 / 6",
                "STAGE 3B PASS",
                "STAGE 3B / 6",
                "STAGE 3A PASS",
                "STAGE 3A / 6",
                "STAGE 2 PASS",
                "STAGE 2 / 6",
                "ASYNC-MC LAUNCH",
                "STAGE 1 PASS",
                "STAGE 1 / 6",
            ):
                if marker in line:
                    m_st = re.search(r"Step(\d{2})", "\n".join(lines[-25:]))
                    if m_st and marker in ("STAGE 2 / 6", "STAGE 3A / 6", "STAGE 3B / 6"):
                        return f"{marker} (Step{m_st.group(1)})"
                    return marker
        return "running"
    except Exception:
        return "running"


def _read_object(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Malformed {path.name}")
    return data


def _review_history(audit: Path) -> list:
    """A lost POST acknowledgement cannot be recovered by resubmitting."""
    from core.independent_review import history
    if (audit / "hold").exists():
        raise ValueError("Upstream correction pending")
    rows = history(audit)
    if rows and "review" not in rows[-1] and (
            not rows[-1].get("response_id") or "terminal" in rows[-1]):
        raise ValueError("Unresolved supervisor attempt. Inspect the original submission")
    # Historical approvals can include an older unanswered reservation followed by
    # a completed review. A live response ID, however, must never be orphaned.
    if any(row.get("response_id") and "review" not in row and "terminal" not in row for row in rows[:-1]):
        raise ValueError("Earlier supervisor attempt is unresolved")
    return rows


def _archive_previous_drafts(staging: Path, config_ids: List[str]) -> int:
    """Preserve the run history and all model usage across a clean regeneration."""
    import fcntl
    archived = 0
    for cid in config_ids:
        root = staging / cid
        if not root.exists():
            continue
        audit = root / "00_audit"
        audit.mkdir(exist_ok=True)
        with (audit / ".workflow.lock").open("a+") as fh:
            fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
            if (audit / "hold").exists():
                raise ValueError(f"{cid} has a pending correction")
            if (audit / "execution_approval.json").exists():
                if not (audit / "supervisor_attempt_01.json").is_file():
                    raise ValueError(f"Missing supervisor history for approved {cid}")
            else:
                prior = _review_history(audit)
                if prior and "review" not in prior[-1]:
                    raise ValueError(f"Retrieve the pending {cid} supervisor response before regeneration")
            dest = staging / "archive" / cid / str(time.time_ns())
            dest.mkdir(parents=True)
            for item in root.iterdir():
                if item != audit:
                    item.rename(dest / item.name)
            (dest / "00_audit").mkdir()
            for item in audit.iterdir():
                if item.name in (".workflow.lock", "model_usage.jsonl") or item.name.startswith(
                        ("supervisor_", "review_slice_", "review_retry_", "review_decision_", "review_revision_")):
                    continue
                item.rename(dest / "00_audit" / item.name)
            archived += 1
    return archived


def _draft_resume(root: Path, spec: RLConfigSpec) -> list[str]:
    """Unreviewed work can resume at a compiler checkpoint. All checks run again."""
    cid = spec.config_id
    micro = root / "01_microscopic_equations" / f"{cid}_microscopic_equations.json"
    if not micro.is_file():
        return []
    steps = [root / "02_math_and_wolfram" / f"Step{i:02d}_verified.json"
             for i in range(1, spec.num_dmft_steps + 1)]
    if not all(p.is_file() and p.stat().st_mtime >= micro.stat().st_mtime
               and str(_read_object(p).get("derivation_chain_summary", "")).strip() for p in steps):
        return ["--from-stage", "2"]
    latest = max(p.stat().st_mtime for p in steps)
    for language, ext in (("lean4", "lean"), ("coq", "v")):
        proofs = root / "03_formal_verification" / language
        log = proofs / "verification_log.txt"
        if (not (proofs / f"MasterChain_{cid}_DMFT.{ext}").is_file()
                or not log.is_file() or log.stat().st_mtime < latest or "PASSED" not in log.read_text()):
            return ["--from-stage", "3"]
    return ["--from-stage", "4"]


def _resume_args(root: Path, spec: RLConfigSpec, grid: dict, *,
                 resume_drafts: bool, clean_restart: bool = False) -> list[str]:
    """Choose what to reverify, never authorize a GPU run or a new review here."""
    audit = root / "00_audit"
    compute = root / "04_compute_and_curves"
    cid = spec.config_id
    prior = _review_history(audit)
    pending = bool(prior) and "review" not in prior[-1]
    preflight = audit / "code_preflight.json"
    receipt = audit / "execution_approval.json"
    summary = compute / "results" / f"{cid}_master_compute_summary.json"
    if (audit / "manual_review.json").exists() and not (audit / "workflow_run_manifest.json").is_file():
        raise ValueError("Missing workflow manifest for signed results")
    if not receipt.exists() and (summary.exists() or (audit / "result_review.json").exists()
                                 or (audit / "manual_review.json").exists()):
        raise ValueError("Missing execution approval for existing results")
    if not preflight.exists() and not receipt.exists():
        # A clean restart deliberately archives the former preflight. Its retained
        # review records still limit billing on the regenerated material.
        if pending or (not clean_restart and (prior or any(audit.glob("review_slice_*.json")))):
            raise ValueError("Missing code preflight for existing review")
        return _draft_resume(root, spec) if resume_drafts else []

    hashes = {name: hashlib.sha256((compute / name).read_bytes()).hexdigest()
              for name in ("micro_mc_impl.py", "macro_dmft_impl.py")}
    if preflight.exists():
        check = _read_object(preflight)
        if (check.get("config_id") != cid or check.get("sha256") != hashes
                or any(f"SMOKE_{role.upper()}_4ENV_OK" not in check["fp64"][role]
                       for role in ("micro", "macro"))
                or "PRE_SSH_CONSISTENCY" not in check["paired"]):
            raise ValueError("Stale or incomplete code preflight")
    if pending:
        from core import independent_review as ir
        from core.supervisor import build_bundle
        # Do this offline before allowing a worker to rebind slots or request
        # missing slices against a changed source.
        bundle = build_bundle(spec, root, grid, SRC_ROOT / "templates/remote_grid_runner.py")
        packet = ir.joint_packet(bundle, ir.read_slices(bundle, audit))
        if receipt.exists() or ir.digest(ir.joint_payload(packet)) != prior[-1]["digest"]:
            raise ValueError("Pending review belongs to different inputs")

    if receipt.exists():
        approval = _read_object(receipt)
        if not prior or not approval.get("digest") or approval.get("config_id") != cid:
            raise ValueError("Inconsistent approval or supervisor history")
        runner = compute / "remote_grid_runner.py"
        if not runner.exists() and not summary.exists():
            runner = SRC_ROOT / "templates/remote_grid_runner.py"
        hashes["remote_grid_runner.py"] = hashlib.sha256(runner.read_bytes()).hexdigest()
        hashes["deadly_triad_grid.json"] = hashlib.sha256(
            json.dumps(grid, indent=2, ensure_ascii=False).encode()).hexdigest()
        if any(approval["sha256"].get(name) != value for name, value in hashes.items()):
            raise ValueError("Execution inputs differ from approval")
        if summary.exists():
            result = _read_object(summary)
            if (result.get("config_id") != cid or result.get("review_digest") != approval["digest"]
                    or any(result.get(f"{label}_sha256") != hashes[name] for label, name in (
                        ("micro_code", "micro_mc_impl.py"), ("macro_code", "macro_dmft_impl.py"),
                        ("runner", "remote_grid_runner.py"), ("grid", "deadly_triad_grid.json")))):
                raise ValueError("GPU summary does not match approval")
            # Reuse the approved grid regardless of the measured discrepancies.
            return ["--from-stage", "5"]
        if ((audit / "result_review.json").exists() or (audit / "manual_review.json").exists()
                or (audit / "workflow_run_manifest.json").exists()):
            raise ValueError("Missing GPU summary for completed run")
    return ["--from-stage", "4", "--reuse-certified-stage4-code"]


def _completion_record(root: Path, spec: RLConfigSpec, grid: dict, supervisor_cfg: dict,
                       attempt: int, wall: float, *, cached: bool) -> dict:
    """Verify skipped results offline. A workflow success alone is not a signature."""
    from core.manual_review import evidence, verify
    from run_workflow import _validate_comparison_metrics

    cid = spec.config_id
    audit = root / "00_audit"
    compute = root / "04_compute_and_curves"
    results = compute / "results"
    rm = _read_object(audit / "workflow_run_manifest.json")
    report = _read_object(audit / "result_review.json")
    isolation = _read_object(audit / "agent_isolation_manifest.json")
    summary = _read_object(results / f"{cid}_master_compute_summary.json")
    agg = summary["aggregate_metrics"]
    if isolation.get("config_id") != cid or any(isolation.get(k) is not True for k in (
            "all_gatekeepers_passed", "zero_memory_sharing_enforced", "zero_locked_fallback_used")):
        raise ValueError("Failed agent isolation audit")
    if ((audit / "hold").exists() or report.get("config_id") != cid or report.get("conditions") != 104
            or [r["cell_id"] for r in report.get("condition_records", [])] != [r["cell_id"] for r in summary["conditions"]]
            or rm.get("config_id") != cid or rm.get("review_status") != "pending_manual_review"
            or rm.get("supervisor") != _read_object(audit / "execution_approval.json")
            or rm["supervisor"]["config_id"] != cid or summary.get("config_id") != cid
            or not rm["supervisor"]["digest"] or rm["supervisor"]["digest"] != summary["review_digest"]
            or rm.get("executed_server_id") is None
            or rm.get("zero_memory_sharing_enforced") is not True
            or rm.get("zero_locked_fallback_used") is not True
            or rm.get("gpu_aggregate_metrics") != agg
            or rm.get("all_gatekeepers_passed") is not True):
        raise ValueError("Incomplete or inconsistent workflow manifest")
    _validate_comparison_metrics(cid, summary)
    signed = (audit / "manual_review.json").is_file()
    if signed:
        verify(root)
    if cached:
        from core.supervisor import supervise
        from validators.result_audit import audit_results, render_comparison_report
        if not signed:
            evidence(root)
        receipt = supervise(spec, root, grid, compute / "remote_grid_runner.py",
                            supervisor_cfg, None, resume_only=True)
        actual = audit_results(cid, results, grid)
        if (receipt != rm["supervisor"] or actual != report
                or render_comparison_report(summary, actual) != (results / f"{cid}_comparison.md").read_text()):
            raise ValueError("Stale execution approval, result audit or conclusions")
    return {
        "config_id": cid,
        "route": spec.dmft_route,
        "tuple": f"({spec.objective},{spec.solver},{spec.behavior},{spec.sampling},{spec.kc},{spec.ka})",
        "status": "CERTIFIED" if signed else "PENDING_MANUAL_REVIEW",
        "manual_review_verified": signed,
        "attempt": attempt,
        "wall_sec": rm.get("total_wall_seconds", 0.0) if cached else wall,
        "agents_invoked": rm.get("total_independent_agents_invoked"),
        "micro_card_uid": (rm.get("async_micro_mc_overlap_metrics") or {}).get("micro_card_uid"),
        "macro_card_uid": rm.get("executed_card_uid"),
        "s1_dyn_err_pct": agg.get("env_feature_4x4_median_dyn_l2_err_pct"),
        "s1_noise_err_pct": agg.get("env_feature_4x4_median_noise_full_matrix_err_pct",
                                    agg.get("env_feature_4x4_median_noise_30kx30k_err_pct")),
        "c2_dyn_err_pct": agg.get("c2_satisfied_median_dyn_l2_err_pct"),
        "c2_noise_err_pct": agg.get("c2_satisfied_median_noise_full_matrix_err_pct",
                                    agg.get("c2_satisfied_median_noise_30kx30k_err_pct")),
        "pdf_path": (rm.get("deliverables") or {}).get("derivation_pdf"),
    }


def _retryable_error(tail: str) -> bool:
    # Do not replay earlier transient warnings on a later mathematical failure.
    if any(marker in tail for marker in (
            "Gatekeeper FAILED", "Circuit Breaker FAILED", "Consistency Gate REJECTED",
            "independent revision audit", "individual decisions", "Upstream correction pending",
            "ValueError:", "AssertionError:", "FATAL CONCURRENCY LOCK")):
        return False
    return any(marker in tail for marker in (
        "nodename nor servname provided", "Temporary failure in name resolution",
        "Could not resolve hostname", "Network is unreachable", "No route to host",
        "Connection reset by peer", "RemoteDisconnected", "Operation timed out",
        "Connection timed out", "TimeoutError", "(exit 255)"))


def print_hardware_manifest(manifest: Dict[str, Any]) -> None:
    print("=" * 108, flush=True)
    print(
        f"  DYNAMIC MULTI-SERVER GPU POOL INVENTORY  |  Servers={manifest['total_servers']}  |  "
        f"Physical GPUs={manifest['total_physical_gpus']}  |  Primary Parallel GPU Slots={manifest['total_primary_gpu_slots']}",
        flush=True,
    )
    print("=" * 108, flush=True)
    for srv in manifest.get("servers", []):
        print(
            f"  • [{srv['server_id']}] {srv['user']}@{srv['host']}:{srv['port']}  |  host={srv['hostname']}  |  "
            f"CPUs={srv['cpu_cores']}  |  PyTorch={srv['torch_version']}  |  MPL={srv['matplotlib_version']}  |  "
            f"python={srv['remote_python']}",
            flush=True,
        )
        for c in srv.get("cards", []):
            print(
                f"      └─ {c['card_uid']:<18} | {c['gpu_name']:<26} | VRAM={c['vram_total_gb']:>5.1f} GB "
                f"(free {c['vram_free_gb']:>5.1f} GB) | slots={c['primary_slots']} | "
                f"cell_workers={c['remote_cell_workers']} | torch_threads={c['remote_torch_threads']}",
                flush=True,
            )
    print("=" * 108, flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Dynamic Multi-Server GPU Pool Auto-Claiming Continuous DMFT Derivation & Computation Supervisor (v3.3)"
    )
    ap.add_argument("--grid-config", type=Path, default=REPO_ROOT / "configs/deadly_triad_grid.yaml")
    ap.add_argument("--start", type=str, default="V0001", help="Start config ID (default: V0001)")
    ap.add_argument("--end", type=str, default="V0030", help="End config ID inclusive (default: V0030)")
    ap.add_argument(
        "--configs",
        type=str,
        default=None,
        help="Optional explicit comma-separated config list (overrides --start/--end)",
    )
    ap.add_argument(
        "--register-server",
        nargs=5,
        metavar=("SERVER_ID", "HOST", "PORT", "USER", "PASSWORD"),
        action="append",
        default=None,
        help="Register or update a remote GPU server in the dynamic GPU pool (stores host in .cluster_state/gpu_pool_servers.json and chmod-600 token in ~/.ssh/dmft_pool_tokens.json)",
    )
    ap.add_argument(
        "--replace-servers",
        action="store_true",
        help="When combined with --register-server, replace the entire server registry instead of merging with older servers",
    )
    ap.add_argument(
        "--probe-only",
        action="store_true",
        help="Provision & verify all remote GPU servers and print hardware manifest without launching derivations",
    )
    ap.add_argument(
        "--reprobe",
        action="store_true",
        help="Force fresh SSH provisioning & per-GPU FP64 verification before starting pool execution",
    )
    ap.add_argument(
        "--clean-restart",
        action="store_true",
        help="Archive prior drafts and regenerate from stage 1 while retaining billing and review history",
    )
    ap.add_argument(
        "--skip-completed",
        action="store_true",
        help="Audit completed jobs offline without rerendering",
    )
    ap.add_argument(
        "--resume-verified-stages",
        action="store_true",
        help="Resume unreviewed drafts from their last verified stage. Reviewed inputs always require exact replay",
    )
    ap.add_argument(
        "--concurrent-configs",
        type=int,
        default=None,
        help="Number of concurrent auto-claiming configuration pipelines (defaults to total_primary_gpu_slots)",
    )
    ap.add_argument(
        "--agents-per-config",
        type=int,
        default=4,
        help="Max parallel stateless LLM agents inside each config worker (default: 4)",
    )
    # Accept the retired threshold from older launch scripts without forwarding it.
    ap.add_argument("--max-error-tolerance-pct", type=float, help=argparse.SUPPRESS)
    ap.add_argument(
        "--transient-retries",
        type=int,
        default=1,
        help="Retries allowed ONLY for transient network/API timeouts (default: 1)",
    )
    ap.add_argument(
        "--circuit-breaker-max-hard-failures",
        type=int,
        default=5,
        help="Number of distinct configs with hard physics/audit failures required to halt the entire cluster (default: 5; per-config failures below this threshold are quarantined without killing active sibling GPU workers)",
    )
    ap.add_argument(
        "--workflow-config",
        type=Path,
        default=REPO_ROOT / "configs" / "workflow_config.yaml",
    )
    args = ap.parse_args()

    wf_cfg: Dict[str, Any] = load_workflow_config(args.workflow_config)
    ws_root = Path(wf_cfg["project"].get("workspace_root") or REPO_ROOT).resolve()
    cluster_dir = Path(wf_cfg["project"].get("cluster_state_dir") or (ws_root / ".cluster_state")).resolve()
    cluster_dir.mkdir(parents=True, exist_ok=True)
    status_json_path = cluster_dir / "pool_status.json"
    supervisor_log_path = cluster_dir / "pool_supervisor.log"

    if args.register_server:
        srv_json_path = cluster_dir / "gpu_pool_servers.json"
        shared_tok_path = cluster_dir / ".dmft_pool_tokens.json"
        tok_json_path = Path(os.path.expanduser("~/.ssh/dmft_pool_tokens.json"))
        tok_json_path.parent.mkdir(parents=True, exist_ok=True)

        existing_srvs: List[Dict[str, Any]] = []
        if srv_json_path.exists() and not args.replace_servers:
            try:
                loaded_s = json.loads(srv_json_path.read_text(encoding="utf-8"))
                existing_srvs = list(loaded_s.get("servers", loaded_s) if isinstance(loaded_s, dict) else loaded_s)
            except Exception:
                existing_srvs = []
        srv_by_id = {str(s["server_id"]): s for s in existing_srvs if isinstance(s, dict) and "server_id" in s}

        existing_toks: Dict[str, str] = {}
        if not args.replace_servers:
            for p_tok in (shared_tok_path, tok_json_path):
                if p_tok.exists():
                    try:
                        existing_toks.update(dict(json.loads(p_tok.read_text(encoding="utf-8"))))
                    except Exception:
                        pass

        for sid, host, port_s, user, pw in args.register_server:
            srv_by_id[sid] = {
                "server_id": sid,
                "host": host,
                "port": int(port_s),
                "user": user,
                "remote_python": "auto",
                "remote_work_root": "/root/dmft_constrained_agents_runs",
            }
            existing_toks[sid] = pw
            print(f"[REGISTERED] {sid} -> {user}@{host}:{int(port_s)}", flush=True)

        srv_json_path.write_text(
            json.dumps({"servers": list(srv_by_id.values())}, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        for p_tok in (shared_tok_path, tok_json_path):
            try:
                p_tok.write_text(json.dumps(existing_toks, indent=2, ensure_ascii=False), encoding="utf-8")
                p_tok.chmod(0o600)
            except Exception:
                pass
        args.reprobe = True

    pool_cfg = load_effective_pool_config(wf_cfg)
    manifest_path = Path(pool_cfg["manifest_path"])

    if args.probe_only or args.reprobe or not manifest_path.exists():
        manifest = provision_and_probe_gpu_pool(wf_cfg, install_missing=True)
        print_hardware_manifest(manifest)
        if args.probe_only:
            return
    else:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        # Auto-reprobe if server list changed
        known_sids = {str(s.get("server_id")) for s in manifest.get("servers", [])}
        cfg_sids = {str(s.get("server_id")) for s in pool_cfg.get("servers", [])}
        if not cfg_sids.issubset(known_sids):
            manifest = provision_and_probe_gpu_pool(wf_cfg, install_missing=True)
        print_hardware_manifest(manifest)

    pool_mgr = DynamicGPUPoolManager(wf_cfg=wf_cfg, manifest=manifest)
    catalog = ConfigCatalog(Path(wf_cfg["project"]["classification_tsv"]))

    if args.configs:
        target_configs = list(dict.fromkeys(
            catalog.get(x.strip()).config_id for x in args.configs.split(",") if x.strip()))
    else:
        n0 = _parse_cfg_num(args.start)
        n1 = _parse_cfg_num(args.end)
        if n1 < n0:
            raise ValueError(f"--end ({args.end}) must be >= --start ({args.start})")
        target_configs = [catalog.get(_fmt_cfg_id(i)).config_id for i in range(n0, n1 + 1)]

    sup_log_fh = supervisor_log_path.open("a", encoding="utf-8")

    def _log(msg: str) -> None:
        ts = time.strftime("%H:%M:%S")
        line = f"[{ts}] [POOL-SUPERVISOR] {msg}"
        print(line, flush=True)
        sup_log_fh.write(line + "\n")
        sup_log_fh.flush()

    staging = cluster_dir / "runs"
    if args.clean_restart:
        _log(f"Executing `--clean-restart` across {len(target_configs)} configurations ({target_configs[0]}..{target_configs[-1]})...")
        archived = _archive_previous_drafts(staging, target_configs)
        _log(f"Archived {archived} prior local drafts. Remote runs use fresh isolated directories.")

    total_gpu_slots = max(1, int(manifest.get("total_primary_gpu_slots", len(pool_mgr.cards))))
    # Match concurrent config pipelines to total GPU slots (with +1 pipeline overlap buffer capped at 12)
    num_workers = (
        max(1, int(args.concurrent_configs))
        if args.concurrent_configs is not None
        else min(len(target_configs), min(12, total_gpu_slots + 1))
    )

    task_q: "queue.Queue[str]" = queue.Queue()
    completed_records: Dict[str, Dict[str, Any]] = {}
    failed_records: Dict[str, Dict[str, Any]] = {}
    hard_violation_cids: Set[str] = set()
    active_workers: Dict[str, Dict[str, Any]] = {}
    active_procs: Dict[str, subprocess.Popen[str]] = {}
    max_hard_failures_before_halt = max(1, int(args.circuit_breaker_max_hard_failures))

    state_lock = threading.Lock()
    circuit_breaker_event = threading.Event()
    circuit_breaker_reason: List[str] = []
    t_cluster_start = time.monotonic()

    grid = yaml.safe_load(args.grid_config.read_text(encoding="utf-8"))
    for cid in target_configs:
        task_q.put(cid)

    def _write_status_snapshot(overall_state: str) -> None:
        ledger_cards: Dict[str, Any] = {}
        if pool_mgr.ledger_path.exists():
            try:
                ledger_cards = json.loads(pool_mgr.ledger_path.read_text(encoding="utf-8")).get("cards", {})
            except Exception:
                ledger_cards = {}

        with state_lock:
            active_snap = {}
            for cid, info in sorted(active_workers.items()):
                sp = catalog.get(cid)
                clog = staging / sp.config_id / "00_audit" / "workflow_console.log"
                active_snap[cid] = {
                    **info,
                    "elapsed_sec": round(time.monotonic() - info["t0_mono"], 1),
                    "latest_stage": _extract_latest_stage_from_log(clog),
                }
            # Remove non-serializable monotonic float
            for v in active_snap.values():
                v.pop("t0_mono", None)

            min_rounds = 0
            if ledger_cards:
                min_rounds = min(
                    int(c.get("micro_leases", 0)) + int(c.get("full_leases", 0))
                    for c in ledger_cards.values()
                )

            not_started_ids = [
                c for c in target_configs
                if c not in completed_records and c not in active_snap and c not in failed_records
            ]

            snap = {
                "updated_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                "overall_state": overall_state,
                "circuit_breaker_tripped": circuit_breaker_event.is_set(),
                "circuit_breaker_reason": circuit_breaker_reason[0] if circuit_breaker_reason else None,
                "elapsed_wall_seconds": round(time.monotonic() - t_cluster_start, 2),
                "target_range": f"{target_configs[0]}..{target_configs[-1]}",
                "total_target_configs": len(target_configs),
                "completed_count": len(completed_records),
                "active_count": len(active_snap),
                "queued_remaining_count": len(not_started_ids),
                "failed_count": len(failed_records),
                "concurrent_worker_slots": num_workers,
                "physical_gpu_count": len(pool_mgr.cards),
                "min_primary_rounds_across_all_gpus": min_rounds,
                "per_gpu_card_stats": ledger_cards,
                "active_configs": active_snap,
                "queued_configs": not_started_ids,
                "completed_configs": dict(sorted(completed_records.items())),
                "failed_configs": dict(sorted(failed_records.items())),
            }
        tmp_s = status_json_path.parent / f".{status_json_path.name}.tmp.{os.getpid()}.{threading.get_ident()}"
        tmp_s.write_text(json.dumps(snap, indent=2, ensure_ascii=False), encoding="utf-8")
        tmp_s.replace(status_json_path)

    def _trip_circuit_breaker(reason: str) -> None:
        with state_lock:
            if not circuit_breaker_event.is_set():
                circuit_breaker_event.set()
                circuit_breaker_reason.append(reason)
            procs_to_stop = list(active_procs.items())
        _log(f"!!! CIRCUIT-BREAKER TRIPPED !!! Halting all derivations & GPU tasks immediately: {reason}")
        for cid, p in procs_to_stop:
            try:
                if p.poll() is None:
                    os.killpg(os.getpgid(p.pid), signal.SIGTERM)
            except Exception:
                try:
                    p.terminate()
                except Exception:
                    pass
        _write_status_snapshot("HALTED_CIRCUIT_BREAKER")

    def _sig_stop(signum: int, _frame: Any) -> None:
        _trip_circuit_breaker(f"Received OS signal {signum}")
        sys.exit(128 + signum)

    signal.signal(signal.SIGTERM, _sig_stop)
    signal.signal(signal.SIGINT, _sig_stop)

    python_bin = str(wf_cfg["toolchains"]["python_bin"])
    run_wf_script = str((SRC_ROOT / "run_workflow.py").resolve())

    def _worker_loop(worker_idx: int) -> None:
        while not circuit_breaker_event.is_set():
            try:
                cid = task_q.get_nowait()
            except queue.Empty:
                return

            try:
                sp = catalog.get(cid)
                out_dir = staging / sp.config_id
                runner_log_dir = cluster_dir / "worker_logs"
                runner_log_dir.mkdir(parents=True, exist_ok=True)

                max_tries = 1 + max(0, int(args.transient_retries))
                succeeded = False
                last_err_reason = ""
                attempt = 1
                is_hard_physics_or_audit_violation = False

                while attempt <= max_tries:
                    if circuit_breaker_event.is_set():
                        break

                    t_c0 = time.monotonic()
                    with state_lock:
                        active_workers[cid] = {
                            "worker_slot": worker_idx,
                            "attempt": attempt,
                            "started_at": time.strftime("%H:%M:%S"),
                            "t0_mono": t_c0,
                            "route": sp.dmft_route,
                        }
                    _log(
                        f"[Worker#{worker_idx:02d}] AUTO-CLAIMED `{cid}` ({sp.dmft_route}, "
                        f"kc={sp.kc}, ka={sp.ka}, samp={sp.sampling}, try={attempt}/{max_tries}) | "
                        f"Queue remaining={task_q.qsize()}"
                    )
                    _write_status_snapshot("RUNNING")

                    cmd = [
                        python_bin,
                        "-u",
                        run_wf_script,
                        cid,
                        "--workflow-config", str(args.workflow_config),
                        "--grid-config", str(args.grid_config),
                        "--output-dir", str(out_dir),
                        "--max-parallel-agents", str(args.agents_per_config),
                        "--no-color",
                    ]
                    try:
                        plan = _resume_args(
                            out_dir, sp, grid,
                            resume_drafts=(args.resume_verified_stages and not args.clean_restart) or attempt > 1,
                            clean_restart=args.clean_restart,
                        )
                        audit = out_dir / "00_audit"
                        manifest_file = audit / "workflow_run_manifest.json"
                        cached = plan == ["--from-stage", "5"] and manifest_file.is_file() and (
                            args.skip_completed or (audit / "manual_review.json").is_file()
                        )
                        if not cached:
                            cmd.extend(plan)
                            wlog_path = runner_log_dir / f"{cid}_try{attempt}.log"
                            with wlog_path.open("w", encoding="utf-8") as wlf:
                                proc = subprocess.Popen(
                                    cmd,
                                    cwd=str(ws_root),
                                    stdin=subprocess.DEVNULL,
                                    stdout=wlf,
                                    stderr=subprocess.STDOUT,
                                    start_new_session=True,
                                )
                                with state_lock:
                                    active_procs[cid] = proc
                                rc = proc.wait()
                                with state_lock:
                                    active_procs.pop(cid, None)
                            if circuit_breaker_event.is_set():
                                with state_lock:
                                    active_workers.pop(cid, None)
                                break
                            if rc != 0:
                                tail = "\n".join(wlog_path.read_text(
                                    encoding="utf-8", errors="replace").splitlines()[-25:])
                                last_err_reason = f"{cid} exited with code {rc}.\n{tail}"
                                transient = _retryable_error(tail)
                                if not transient or attempt >= max_tries:
                                    is_hard_physics_or_audit_violation = not transient
                                    break
                                _log(f"[Worker#{worker_idx:02d}] Network failure for {cid}. "
                                     f"Resuming from verified inputs ({attempt + 1}/{max_tries}).")
                                attempt += 1
                                time.sleep(min(60, 5 * attempt))
                                continue
                        wall_s = round(time.monotonic() - t_c0, 2)
                        record = _completion_record(out_dir, sp, grid, wf_cfg["supervisor"],
                                                    attempt, wall_s, cached=bool(cached))
                    except Exception as exc:
                        # A failed offline audit must never fall back to starting over.
                        last_err_reason = f"{cid} {type(exc).__name__}: {exc}"
                        is_hard_physics_or_audit_violation = True
                        break
                    with state_lock:
                        active_workers.pop(cid, None)
                        completed_records[cid] = record
                    _log(f"[Worker#{worker_idx:02d}] {record['status']} {cid} in {wall_s:.1f}s "
                         f"| cached={bool(cached)} | S1(Dyn={record['s1_dyn_err_pct']}%, "
                         f"Noise={record['s1_noise_err_pct']}%) | C2(Dyn={record['c2_dyn_err_pct']}%, "
                         f"Noise={record['c2_noise_err_pct']}%) | Done={len(completed_records)}/{len(target_configs)}")
                    _write_status_snapshot("RUNNING")
                    succeeded = True
                    break

                if not succeeded and not circuit_breaker_event.is_set():
                    should_trip_cluster = False
                    hard_count_now = 0
                    with state_lock:
                        active_workers.pop(cid, None)
                        failed_records[cid] = {
                            "config_id": cid,
                            "status": "FAILED",
                            "hard_physics_or_audit_violation": bool(is_hard_physics_or_audit_violation),
                            "error": last_err_reason,
                        }
                        if is_hard_physics_or_audit_violation:
                            hard_violation_cids.add(cid)
                            hard_count_now = len(hard_violation_cids)
                            if hard_count_now >= max_hard_failures_before_halt:
                                should_trip_cluster = True
                    if should_trip_cluster:
                        _trip_circuit_breaker(
                            f"Systemic hard gatekeeper failures ({hard_count_now}/{max_hard_failures_before_halt}): "
                            + (last_err_reason.splitlines()[0] if last_err_reason else f"{cid} failed")
                        )
                    elif is_hard_physics_or_audit_violation:
                        _log(
                            f"[Worker#{worker_idx:02d}] [ISOLATED-GATEKEEPER-FAILURE] Quarantined `{cid}` "
                            f"(hard_failures={hard_count_now}/{max_hard_failures_before_halt}) while keeping "
                            f"all active sibling GPU workers running: "
                            f"{last_err_reason.splitlines()[0] if last_err_reason else cid}"
                        )
                        _write_status_snapshot("RUNNING")
                    else:
                        _log(
                            f"[Worker#{worker_idx:02d}] ERROR `{cid}` exhausted {max_tries} attempts without physics violation; "
                            "recorded failure while allowing active sibling workers to finish cleanly."
                        )
                        _write_status_snapshot("RUNNING")
            finally:
                task_q.task_done()

    _log(
        f"Starting Auto-Claiming Multi-Server Pool: {len(target_configs)} configs ({target_configs[0]}..{target_configs[-1]}) | "
        f"Workers={num_workers} | Physical GPUs={len(pool_mgr.cards)} | Agents/Config={args.agents_per_config}"
    )
    _write_status_snapshot("RUNNING")

    threads: List[threading.Thread] = []
    for w_i in range(1, num_workers + 1):
        t = threading.Thread(target=_worker_loop, args=(w_i,), name=f"pool_worker_{w_i:02d}", daemon=False)
        t.start()
        threads.append(t)
        time.sleep(0.35)

    # Periodic heartbeat snapshot thread
    stop_hb = threading.Event()

    def _heartbeat_loop() -> None:
        while not stop_hb.wait(timeout=20.0):
            if circuit_breaker_event.is_set():
                break
            _write_status_snapshot("RUNNING")

    hb_thread = threading.Thread(target=_heartbeat_loop, daemon=True)
    hb_thread.start()

    for t in threads:
        t.join()
    stop_hb.set()

    total_wall = round(time.monotonic() - t_cluster_start, 2)
    if circuit_breaker_event.is_set():
        final_state = "HALTED_CIRCUIT_BREAKER"
    elif failed_records or len(completed_records) != len(target_configs):
        final_state = "COMPLETED_WITH_FAILURES"
    elif any(row["status"] != "CERTIFIED" for row in completed_records.values()):
        final_state = "PENDING_MANUAL_REVIEW"
    else:
        final_state = "COMPLETED_ALL_CERTIFIED"
    _write_status_snapshot(final_state)

    final_snap = json.loads(status_json_path.read_text(encoding="utf-8"))
    _log(
        f"=== POOL EXECUTION FINISHED: state={final_state} | completed={len(completed_records)}/{len(target_configs)} | "
        f"min_rounds_per_gpu={final_snap.get('min_primary_rounds_across_all_gpus')} | wall={total_wall:.1f}s ==="
    )
    sup_log_fh.close()
    if circuit_breaker_event.is_set() or failed_records or len(completed_records) != len(target_configs):
        sys.exit(1)


if __name__ == "__main__":
    main()
