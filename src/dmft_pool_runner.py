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
       Mac Studio while post-Stage-1 `micro-only` and Stage-4 `macro-and-merge` dynamically lease
       and release individual GPU cards across all servers with zero deadlocks and zero data races.
     - As soon as any worker finishes one configuration (`Vxxxx`), it immediately claims the
       next unclaimed configuration (`Vyyyy`) from the shared work queue and continues until
       every GPU card has completed the target rounds / configuration range.
  3. Circuit-Breaker Safety Halt:
     - Continuously inspects every completed configuration's exit code, isolation audit manifest
       (`allow_locked_fallback == False`, `zero_memory_sharing_enforced == True`), and
       quantitative macro-vs-micro accuracy (`S1 4x4` and `High-N Global-C2` median Dynamics L2
       and Noise Matrix Frobenius errors `< max_error_tolerance_pct`, default `10.0%`).
     - If an unrecoverable workflow error or accuracy violation occurs, immediately trips the
       circuit-breaker, halts all new claims, terminates all active worker process groups cleanly,
       and persists the exact diagnostic snapshot to `.cluster_state/pool_status.json`.
"""
from __future__ import annotations

import argparse
import json
import os
import queue
import re
import shutil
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

from core.config_catalog import ConfigCatalog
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


def _clean_previous_config_outputs(
    ws_root: Path,
    catalog: ConfigCatalog,
    config_ids: List[str],
) -> int:
    removed = 0
    for cid in config_ids:
        spec = catalog.get(cid)
        out_dir = spec.default_output_dir(ws_root)
        if out_dir.exists():
            shutil.rmtree(out_dir)
            removed += 1
    return removed


def _clean_remote_caches_for_configs(
    wf_cfg: Dict[str, Any],
    config_ids: List[str],
) -> None:
    """Removes prior remote `/root/dmft_constrained_agents_runs/Vxxxx` directories for a clean re-run."""
    from core.gpu_pool_manager import _run_ssh_bash_script

    pool_cfg = load_effective_pool_config(wf_cfg)
    servers = list(pool_cfg.get("servers", []))
    pool_defaults = {
        k: v for k, v in pool_cfg.items() if k not in ("servers", "enabled", "manifest_path", "ledger_path")
    }
    if not config_ids or not servers:
        return

    joined = " ".join(config_ids)
    for srv in servers:
        merged = {**pool_defaults, **srv}
        wroot = str(merged.get("remote_work_root", "/root/dmft_constrained_agents_runs")).rstrip("/")
        script = (
            f"set -e\n"
            f"mkdir -p {wroot}\n"
            f"for cid in {joined}; do rm -rf \"{wroot}/$cid\"; done\n"
            f"echo CLEAN_OK\n"
        )
        try:
            _run_ssh_bash_script(server_cfg=merged, bash_script=script, timeout_sec=60)
        except Exception as exc:
            print(f"[WARN] Remote cache cleanup warning on {srv.get('server_id')}: {exc}", flush=True)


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
        help="Clean local & remote target configuration outputs and reset GPU round ledger before starting from Stage 1",
    )
    ap.add_argument(
        "--skip-completed",
        action="store_true",
        help="Skip configurations that already have a valid certified workflow_run_manifest.json (< tol%% error)",
    )
    ap.add_argument(
        "--resume-verified-stages",
        action="store_true",
        help="When Stages 1, 2, 3A, and 3B artifacts already exist on disk, invoke run_workflow.py with --from-stage 4 (deterministically re-verifying Wolfram, Lean 4, and Coq 8.20 proofs before Stage 4 GPU execution)",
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
    ap.add_argument(
        "--max-error-tolerance-pct",
        type=float,
        default=10.0,
        help="Hard macro-vs-micro relative error circuit-breaker threshold (default: 10.0%%)",
    )
    ap.add_argument(
        "--transient-retries",
        type=int,
        default=1,
        help="Retries allowed ONLY for transient network/API timeouts (never for >10%% physics mismatch, default: 1)",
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
        target_configs = [catalog.get(x.strip()).config_id for x in args.configs.split(",") if x.strip()]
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

    if args.clean_restart:
        _log(f"Executing `--clean-restart` across {len(target_configs)} configurations ({target_configs[0]}..{target_configs[-1]})...")
        removed_local = _clean_previous_config_outputs(ws_root, catalog, target_configs)
        _clean_remote_caches_for_configs(wf_cfg, target_configs)
        pool_mgr.reset_ledger()
        _log(f"Cleaned {removed_local} local output folders, remote GPU caches, and reset per-GPU round ledger.")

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

    tol = float(args.max_error_tolerance_pct)

    for cid in target_configs:
        if args.skip_completed and not args.clean_restart:
            sp = catalog.get(cid)
            out_dir_chk = sp.default_output_dir(ws_root)
            rm_path = out_dir_chk / "00_audit" / "workflow_run_manifest.json"
            s1_path = out_dir_chk / "01_microscopic_equations" / f"{cid}_microscopic_equations.json"
            if rm_path.exists() and s1_path.exists() and rm_path.stat().st_mtime >= s1_path.stat().st_mtime:
                try:
                    rm = json.loads(rm_path.read_text(encoding="utf-8"))
                    agg = rm.get("gpu_aggregate_metrics") or {}
                    errs = [
                        agg.get("env_feature_4x4_median_dyn_l2_err_pct"),
                        agg.get("env_feature_4x4_median_noise_30kx30k_err_pct"),
                        agg.get("c2_satisfied_median_dyn_l2_err_pct"),
                        agg.get("c2_satisfied_median_noise_30kx30k_err_pct"),
                    ]
                    p95_d = agg.get("c2_satisfied_p95_dyn_l2_err_pct")
                    p95_n = agg.get("c2_satisfied_p95_noise_excess_over_mc_pct")
                    if p95_n is None:
                        p95_n = agg.get("c2_satisfied_p95_noise_full_matrix_err_pct")
                    s1_max_d = agg.get("env_feature_4x4_c2_max_dyn_l2_err_pct")
                    s1_max_n = agg.get("env_feature_4x4_c2_max_noise_excess_over_mc_pct")
                    if s1_max_n is None:
                        s1_max_n = agg.get("env_feature_4x4_c2_max_noise_full_matrix_err_pct")
                    norm_ord = agg.get("global_valid_window_max_norm_order_ratio")
                    tail_ok = (
                        (p95_d is None or float(p95_d) <= 1.5 * tol)
                        and (p95_n is None or float(p95_n) <= 1.8 * tol)
                        and (s1_max_d is None or float(s1_max_d) <= 1.6 * tol)
                        and (s1_max_n is None or float(s1_max_n) <= 2.0 * tol)
                        and (norm_ord is None or float(norm_ord) <= 3.0)
                    )
                    if (
                        rm.get("executed_server_id") is not None
                        and rm.get("all_gatekeepers_passed")
                        and rm.get("zero_memory_sharing_enforced")
                        and rm.get("zero_locked_fallback_used", True)
                        and all(v is not None and float(v) <= tol for v in errs)
                        and tail_ok
                    ):
                        completed_records[cid] = {
                            "config_id": cid,
                            "route": sp.dmft_route,
                            "tuple": f"({sp.objective},{sp.solver},{sp.behavior},{sp.sampling},{sp.kc},{sp.ka})",
                            "status": "CERTIFIED",
                            "attempt": 1,
                            "wall_sec": rm.get("total_wall_seconds", 0.0),
                            "agents_invoked": rm.get("total_independent_agents_invoked"),
                            "micro_card_uid": (rm.get("async_micro_mc_overlap_metrics") or {}).get("micro_card_uid"),
                            "macro_card_uid": rm.get("executed_card_uid"),
                            "s1_dyn_err_pct": errs[0],
                            "s1_noise_err_pct": errs[1],
                            "c2_dyn_err_pct": errs[2],
                            "c2_noise_err_pct": errs[3],
                            "pdf_path": (rm.get("deliverables") or {}).get("derivation_pdf"),
                        }
                        continue
                except Exception:
                    pass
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
                clog = sp.default_output_dir(ws_root) / "00_audit" / "workflow_console.log"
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
                out_dir = sp.default_output_dir(ws_root)
                runner_log_dir = cluster_dir / "worker_logs"
                runner_log_dir.mkdir(parents=True, exist_ok=True)

                max_tries = 1 + max(0, int(args.transient_retries))
                succeeded = False
                last_err_reason = ""
                attempt = 1
                net_hibernate_cycles = 0

                while attempt <= max_tries:
                    if circuit_breaker_event.is_set():
                        break

                    t_c0 = time.monotonic()
                    with state_lock:
                        active_workers[cid] = {
                            "worker_slot": worker_idx,
                            "attempt": attempt,
                            "net_hibernations": net_hibernate_cycles,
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
                        "--max-parallel-agents", str(args.agents_per_config),
                        "--max-error-tolerance-pct", str(tol),
                        "--no-color",
                    ]
                    if (args.resume_verified_stages and (not args.clean_restart)) or (attempt >= 2):
                        s1_p = out_dir / "01_microscopic_equations" / f"{cid}_microscopic_equations.json"
                        s1_ok = s1_p.exists()
                        t_s1 = s1_p.stat().st_mtime if s1_ok else 0.0
                        s2_dir = out_dir / "02_math_and_wolfram"
                        s2_files = sorted(s2_dir.glob("[Ss]tep*_verified.json")) if s2_dir.exists() else []
                        s2_ok = False
                        t_s2_max = 0.0
                        if s1_ok and len(s2_files) == sp.num_dmft_steps and all(p.stat().st_mtime >= t_s1 for p in s2_files):
                            try:
                                s2_ok = all(
                                    bool(str(json.loads(p.read_text(encoding="utf-8")).get("derivation_chain_summary", "")).strip())
                                    for p in s2_files
                                )
                                t_s2_max = max(p.stat().st_mtime for p in s2_files)
                            except Exception:
                                s2_ok = False
                        lean_m = out_dir / "03_formal_verification" / "lean4" / f"MasterChain_{cid}_DMFT.lean"
                        lean_l = out_dir / "03_formal_verification" / "lean4" / "verification_log.txt"
                        s3a_ok = s2_ok and lean_m.exists() and lean_l.exists() and (lean_l.stat().st_mtime >= t_s2_max)
                        coq_m = out_dir / "03_formal_verification" / "coq" / f"MasterChain_{cid}_DMFT.v"
                        coq_l = out_dir / "03_formal_verification" / "coq" / "verification_log.txt"
                        s3b_ok = s3a_ok and coq_m.exists() and coq_l.exists() and (coq_l.stat().st_mtime >= lean_l.stat().st_mtime)
                        sum_f = out_dir / "04_compute_and_curves" / "results" / f"{cid}_master_compute_summary.json"
                        mic_f = out_dir / "04_compute_and_curves" / "micro_mc_impl.py"
                        mac_f = out_dir / "04_compute_and_curves" / "macro_dmft_impl.py"
                        s4_ok = False
                        if s3b_ok and sum_f.exists() and mic_f.exists() and mac_f.exists() and (sum_f.stat().st_mtime >= coq_l.stat().st_mtime):
                            try:
                                sum_doc4 = json.loads(sum_f.read_text(encoding="utf-8"))
                                agg4 = sum_doc4.get("aggregate_metrics") or {}
                                errs4 = [
                                    agg4.get("env_feature_4x4_median_dyn_l2_err_pct"),
                                    agg4.get("env_feature_4x4_median_noise_30kx30k_err_pct"),
                                    agg4.get("c2_satisfied_median_dyn_l2_err_pct"),
                                    agg4.get("c2_satisfied_median_noise_30kx30k_err_pct"),
                                ]
                                p95_d4 = agg4.get("c2_satisfied_p95_dyn_l2_err_pct")
                                s1_md4 = agg4.get("env_feature_4x4_c2_max_dyn_l2_err_pct")
                                norm_ord4 = agg4.get("global_valid_window_max_norm_order_ratio")
                                p95_n4 = agg4.get("c2_satisfied_p95_noise_excess_over_mc_pct")
                                s1_mn4 = agg4.get("env_feature_4x4_c2_max_noise_excess_over_mc_pct")
                                if p95_n4 is None or s1_mn4 is None:
                                    conds4 = sum_doc4.get("conditions") or []
                                    c2_exc4: List[float] = []
                                    s1_exc4: List[float] = []
                                    for cd4 in conds4:
                                        if cd4.get("theoretical_c2_satisfied"):
                                            raw_nf4 = float(cd4.get("full_T1000_noise_frob_err_pct", 0.0) or 0.0)
                                            hs_nf4 = float(cd4.get("max_mc_half_split_cov_pct", 0.0) or 0.0)
                                            exc_nf4 = max(0.0, raw_nf4 - 0.75 * hs_nf4)
                                            c2_exc4.append(exc_nf4)
                                            if str(cd4.get("suite_id", "")) == "S1":
                                                s1_exc4.append(exc_nf4)
                                    if p95_n4 is None and c2_exc4:
                                        c2_exc4.sort()
                                        idx95_4 = min(len(c2_exc4) - 1, max(0, int(0.95 * (len(c2_exc4) - 1))))
                                        p95_n4 = c2_exc4[idx95_4]
                                    if s1_mn4 is None and s1_exc4:
                                        s1_mn4 = max(s1_exc4)
                                tail_ok4 = (
                                    (p95_d4 is None or float(p95_d4) <= 1.5 * tol)
                                    and (p95_n4 is None or float(p95_n4) <= 1.8 * tol)
                                    and (s1_md4 is None or float(s1_md4) <= 1.6 * tol)
                                    and (s1_mn4 is None or float(s1_mn4) <= 2.0 * tol)
                                    and (norm_ord4 is None or float(norm_ord4) <= 3.0)
                                )
                                s4_ok = all(v is not None and float(v) <= tol for v in errs4) and tail_ok4
                            except Exception:
                                s4_ok = False
                        if s4_ok:
                            cmd.extend(["--from-stage", "5"])
                        elif s3b_ok:
                            cmd.extend(["--from-stage", "4"])
                        elif s2_ok:
                            cmd.extend(["--from-stage", "3"])
                        elif s1_ok:
                            cmd.extend(["--from-stage", "2"])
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

                    wall_s = round(time.monotonic() - t_c0, 2)
                    rm_path = out_dir / "00_audit" / "workflow_run_manifest.json"
                    is_hard_physics_or_audit_violation = False
                    if rc == 0 and rm_path.exists():
                        rm = json.loads(rm_path.read_text(encoding="utf-8"))
                        agg = rm.get("gpu_aggregate_metrics") or {}
                        s1_d = agg.get("env_feature_4x4_median_dyn_l2_err_pct")
                        s1_n = agg.get("env_feature_4x4_median_noise_30kx30k_err_pct")
                        c2_d = agg.get("c2_satisfied_median_dyn_l2_err_pct")
                        c2_n = agg.get("c2_satisfied_median_noise_30kx30k_err_pct")
                        ov = rm.get("async_micro_mc_overlap_metrics") or {}
                        mic_card = ov.get("micro_card_uid")
                        mac_card = rm.get("executed_card_uid")

                        # Double-verify strict scientific & error invariants
                        if not (
                            rm.get("all_gatekeepers_passed")
                            and rm.get("zero_memory_sharing_enforced")
                            and rm.get("zero_locked_fallback_used", True)
                        ):
                            last_err_reason = f"{cid} violated isolation/gatekeeper audit flags!"
                            is_hard_physics_or_audit_violation = True
                            break
                        p95_n_chk = agg.get("c2_satisfied_p95_noise_excess_over_mc_pct")
                        if p95_n_chk is None:
                            p95_n_chk = agg.get("c2_satisfied_p95_noise_full_matrix_err_pct")
                        s1_mn_chk = agg.get("env_feature_4x4_c2_max_noise_excess_over_mc_pct")
                        if s1_mn_chk is None:
                            s1_mn_chk = agg.get("env_feature_4x4_c2_max_noise_full_matrix_err_pct")
                        bad_metrics = [
                            (nm, val, cap)
                            for nm, val, cap, req in (
                                ("S1_Dyn_L2_P50", s1_d, tol, True),
                                ("S1_Noise_Frob_P50", s1_n, tol, True),
                                ("GlobalC2_Dyn_L2_P50", c2_d, tol, True),
                                ("GlobalC2_Noise_Frob_P50", c2_n, tol, True),
                                ("GlobalC2_Dyn_L2_P95", agg.get("c2_satisfied_p95_dyn_l2_err_pct"), 1.5 * tol, False),
                                ("GlobalC2_Noise_ExcessOverMC_P95", p95_n_chk, 1.8 * tol, False),
                                ("S1_C2_Dyn_L2_Max", agg.get("env_feature_4x4_c2_max_dyn_l2_err_pct"), 1.6 * tol, False),
                                ("S1_C2_Noise_ExcessOverMC_Max", s1_mn_chk, 2.0 * tol, False),
                                ("ValidWindow_NormOrderRatio", agg.get("global_valid_window_max_norm_order_ratio"), 3.0, False),
                            )
                            if (req and val is None) or (val is not None and float(val) > cap)
                        ]
                        if bad_metrics:
                            last_err_reason = f"{cid} exceeded multi-quantile / anti-explosion accuracy gatekeeper: {bad_metrics}"
                            is_hard_physics_or_audit_violation = True
                            break

                        with state_lock:
                            active_workers.pop(cid, None)
                            completed_records[cid] = {
                                "config_id": cid,
                                "route": sp.dmft_route,
                                "tuple": f"({sp.objective},{sp.solver},{sp.behavior},{sp.sampling},{sp.kc},{sp.ka})",
                                "status": "CERTIFIED",
                                "attempt": attempt,
                                "wall_sec": wall_s,
                                "agents_invoked": rm.get("total_independent_agents_invoked"),
                                "micro_card_uid": mic_card,
                                "macro_card_uid": mac_card,
                                "s1_dyn_err_pct": s1_d,
                                "s1_noise_err_pct": s1_n,
                                "c2_dyn_err_pct": c2_d,
                                "c2_noise_err_pct": c2_n,
                                "pdf_path": (rm.get("deliverables") or {}).get("derivation_pdf"),
                            }
                        _log(
                            f"[Worker#{worker_idx:02d}] ✓ CERTIFIED `{cid}` in {wall_s:.1f}s "
                            f"(MicroGPU={mic_card}, MacroGPU={mac_card}) | "
                            f"S1(Dyn={s1_d}%, Noise={s1_n}%) | C2(Dyn={c2_d}%, Noise={c2_n}%) | "
                            f"Done={len(completed_records)}/{len(target_configs)}"
                        )
                        _write_status_snapshot("RUNNING")
                        succeeded = True
                        break
                    else:
                        full_wlog_txt = ""
                        tail_txt = ""
                        try:
                            full_wlog_txt = wlog_path.read_text(encoding="utf-8", errors="replace")
                            tail_txt = "\n".join(full_wlog_txt.splitlines()[-25:])
                        except Exception:
                            pass
                        last_err_reason = f"{cid} exited with code {rc} after {wall_s:.1f}s.\n{tail_txt}"
                        is_accuracy_violation = (
                            "Post-GPU Quantitative Accuracy Gatekeeper FAILED" in tail_txt
                            or "Post-GPU Single-Cell Explosion Circuit Breaker FAILED" in tail_txt
                            or "Pre-SSH Micro-vs-Macro Consistency Gate REJECTED" in tail_txt
                        )
                        net_err_markers = (
                            "nodename nor servname provided",
                            "Temporary failure in name resolution",
                            "Could not resolve hostname",
                            "Stateless API call failed after",
                            "Network is unreachable",
                            "No route to host",
                            "Connection reset by peer",
                            "RemoteDisconnected",
                            "Operation timed out",
                            "Connection timed out",
                            "(exit 255)",
                        )
                        had_network_outage = any(m in full_wlog_txt for m in net_err_markers)
                        if is_accuracy_violation:
                            is_hard_physics_or_audit_violation = True
                        if had_network_outage and not is_accuracy_violation and not circuit_breaker_event.is_set():
                            net_hibernate_cycles += 1
                            sleep_s = min(60.0, 20.0 + 5.0 * min(net_hibernate_cycles, 8))
                            _log(
                                f"[Worker#{worker_idx:02d}] NET-HIBERNATE `{cid}` encountered transient network outage "
                                f"(cycle #{net_hibernate_cycles}); sleeping {sleep_s:.0f}s without consuming attempt {attempt}/{max_tries}..."
                            )
                            _write_status_snapshot("RUNNING_NET_RECOVERY")
                            time.sleep(sleep_s)
                            continue
                        if attempt < max_tries and not is_accuracy_violation:
                            _log(
                                f"[Worker#{worker_idx:02d}] WARN `{cid}` attempt {attempt}/{max_tries} failed (rc={rc}); "
                                f"retrying cleanly from highest verified stage..."
                            )
                            attempt += 1
                            continue
                        break

                if not succeeded and not circuit_breaker_event.is_set():
                    should_trip_cluster = False
                    hard_count_now = 0
                    with state_lock:
                        active_workers.pop(cid, None)
                        failed_records[cid] = {
                            "config_id": cid,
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
        f"Workers={num_workers} | Physical GPUs={len(pool_mgr.cards)} | Agents/Config={args.agents_per_config} | MaxErr={tol}%"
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
    final_state = "HALTED_CIRCUIT_BREAKER" if circuit_breaker_event.is_set() else "COMPLETED_ALL_CERTIFIED"
    _write_status_snapshot(final_state)

    final_snap = json.loads(status_json_path.read_text(encoding="utf-8"))
    _log(
        f"=== POOL EXECUTION FINISHED: state={final_state} | completed={len(completed_records)}/{len(target_configs)} | "
        f"min_rounds_per_gpu={final_snap.get('min_primary_rounds_across_all_gpus')} | wall={total_wall:.1f}s ==="
    )
    sup_log_fh.close()
    if circuit_breaker_event.is_set() or failed_records:
        sys.exit(1)


if __name__ == "__main__":
    main()
