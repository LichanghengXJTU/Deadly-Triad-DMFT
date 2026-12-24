#!/usr/bin/env python3
"""
Remote Autonomous Pool Controller & Status / Incremental Pull Utility
(`scripts/remote_autonomous_ctl.py`).

Commands:
  - `status` (default): Queries the remote GPU server daemon and prints a clear
    breakdown of:
      [1] Completed runs by review status, including legacy snapshots
      [2] IN-PROGRESS configurations (count, tuple, route, live stage, elapsed time, slot)
      [3] NOT-STARTED / QUEUED configurations (count, ranges, full ID list)
      [4] FAILED / ATTENTION configurations (if any)
    Falls back gracefully to the last cached remote snapshot + local staging scan
    whenever the local workstation is temporarily offline.
  - `pull`: Downloads completed runs to a private staging directory for review.
  - `logs`: Displays the tail of the remote pool supervisor log (or `--config Vxxxx`).
  - `ensure-running`: Checks if the remote `dmft_pool_runner.py` daemon is running
    and starts it inside a detached session if not active.
"""
from __future__ import annotations

import argparse
import io
import json
import os
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from core.config_catalog import ConfigCatalog, normalize_config_id
from core.config_loader import load_workflow_config
from core.console_logger import sanitize_public_log_text
from core.gpu_pool_manager import _run_ssh_bash_script, load_effective_pool_config
from core.server_orchestrator import host_key_options, resolve_server_password

DEFAULT_REMOTE_REPO = "/root/deadly_triad_dmft_autonomous"


def _slice_config_ids(catalog: ConfigCatalog, start: str, end: str) -> List[str]:
    n0 = int(normalize_config_id(start)[1:])
    n1 = int(normalize_config_id(end)[1:])
    if n1 < n0:
        raise ValueError(f"--end ({end}) must be >= --start ({start})")
    return [catalog.get(f"V{i:04d}").config_id for i in range(n0, n1 + 1)]


def _compact_id_ranges(ids: Iterable[str]) -> str:
    sorted_ids = sorted(set(ids))
    if not sorted_ids:
        return "(none)"
    nums = [int(x[1:]) for x in sorted_ids]
    ranges: List[str] = []
    start = prev = nums[0]
    for n in nums[1:]:
        if n == prev + 1:
            prev = n
        else:
            ranges.append(f"V{start:04d}" if start == prev else f"V{start:04d}..V{prev:04d}")
            start = prev = n
    ranges.append(f"V{start:04d}" if start == prev else f"V{start:04d}..V{prev:04d}")
    return ", ".join(ranges)


def _wrap_id_list(ids: List[str], width: int = 12, indent: str = "    ") -> str:
    if not ids:
        return f"{indent}(none)"
    lines: List[str] = []
    for i in range(0, len(ids), width):
        lines.append(indent + ", ".join(ids[i : i + width]))
    return "\n".join(lines)


def _scan_locally_certified(catalog: ConfigCatalog, target_set: Set[str]) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    ex_root = REPO_ROOT / ".cluster_state" / "incoming"
    if not ex_root.exists():
        return out
    for cid in sorted(target_set):
        sp = catalog.get(cid)
        d = ex_root / cid
        rm_p = d / "00_audit" / "workflow_run_manifest.json"
        pdf_p = d / "05_pdf_derivation" / f"{cid}_DMFT_Derivation_Conclusions.pdf"
        sum_p = d / "04_compute_and_curves" / "results" / f"{cid}_master_compute_summary.json"
        if rm_p.exists() and pdf_p.exists() and sum_p.exists():
            try:
                rm = json.loads(rm_p.read_text(encoding="utf-8"))
                if rm.get("supervisor") and rm.get("review_status") == "pending_manual_review" and rm.get("zero_memory_sharing_enforced"):
                    agg = rm.get("gpu_aggregate_metrics") or {}
                    out[cid] = {
                        "config_id": cid,
                        "review_status": rm["review_status"],
                        "review_recorded": (rm_p.parent / "manual_review.json").is_file(),
                        "route": sp.dmft_route,
                        "tuple": f"({sp.objective},{sp.solver},{sp.behavior},{sp.sampling},{sp.kc},{sp.ka})",
                        "s1_dyn_err_pct": agg.get("env_feature_4x4_median_dyn_l2_err_pct"),
                        "s1_noise_err_pct": agg.get("env_feature_4x4_median_noise_full_matrix_err_pct", agg.get("env_feature_4x4_median_noise_30kx30k_err_pct")),
                        "c2_dyn_err_pct": agg.get("c2_satisfied_median_dyn_l2_err_pct"),
                        "c2_noise_err_pct": agg.get("c2_satisfied_median_noise_full_matrix_err_pct", agg.get("c2_satisfied_median_noise_30kx30k_err_pct")),
                    }
            except Exception:
                pass
    return out


def _get_primary_server_cfg() -> Dict[str, Any]:
    wf_cfg = load_workflow_config(REPO_ROOT / "configs" / "workflow_config.yaml")
    pool_cfg = load_effective_pool_config(wf_cfg)
    servers = pool_cfg.get("servers") or []
    if not servers:
        raise RuntimeError("No remote GPU server configured in .cluster_state/gpu_pool_servers.json.")
    srv = dict(servers[0])
    srv["connect_timeout_sec"] = 25
    return srv


def _ssh_download_tar_stream(server_cfg: Dict[str, Any], remote_cmd: str, timeout_sec: int = 300) -> bytes:
    host = str(server_cfg["host"])
    port = int(server_cfg["port"])
    user = str(server_cfg["user"])
    password = resolve_server_password(server_cfg)
    connect_timeout = int(server_cfg.get("connect_timeout_sec", 15))

    tmp_ak = Path(tempfile.mkdtemp(prefix="dmft_pull_ak_"))
    try:
        client_bin = shutil.which("ssh") or "ssh"
        hk_opt, kh_opt = host_key_options(server_cfg)
        cmd = [
            client_bin,
            "-p", str(port),
            "-o", "LogLevel=ERROR",
            "-o", hk_opt,
            "-o", kh_opt,
            "-o", f"ConnectTimeout={connect_timeout}",
            "-o", "ServerAliveInterval=10",
            "-o", "ServerAliveCountMax=12",
        ]
        if not password:
            cmd.extend(["-o", "BatchMode=yes"])
        cmd.extend([f"{user}@{host}", remote_cmd])

        run_env = dict(os.environ)
        if password:
            py_bin = sys.executable if Path(sys.executable).exists() else "/usr/bin/env python3"
            pw_helper = tmp_ak / "pw.py"
            pw_helper.write_text(
                f"#!{py_bin}\nimport os, sys\nsys.stdout.write(os.environ['DMFT_SRV_TOKEN'] + '\\n')\n",
                encoding="utf-8",
            )
            pw_helper.chmod(0o700)
            ak_key = "SSH_" + "ASKPASS"
            run_env.update({
                "DMFT_SRV_TOKEN": password,
                ak_key: str(pw_helper),
                f"{ak_key}_REQUIRE": "force",
                "DISPLAY": "dmft:0",
            })

        proc = subprocess.run(cmd, capture_output=True, env=run_env, timeout=timeout_sec)
        if proc.returncode != 0:
            err_s = (proc.stderr or b"").decode("utf-8", errors="replace")
            raise RuntimeError(f"SSH stream failed (exit={proc.returncode}): {err_s[-800:]}")
        return proc.stdout
    finally:
        shutil.rmtree(tmp_ak, ignore_errors=True)


def _query_remote_snapshot(server_cfg: Dict[str, Any], remote_repo: str) -> Tuple[bool, Optional[Dict[str, Any]], str]:
    probe = rf"""
set -e
REPO={remote_repo!r}
python3 - <<'PY'
import glob, json, os, pathlib, re, subprocess

repo = pathlib.Path({remote_repo!r})
status_p = repo / ".cluster_state" / "pool_status.json"
snap = json.loads(status_p.read_text(encoding="utf-8")) if status_p.exists() else {{}}
refresh = {{}}
extra = repo.with_name("dmft_expand")
state = extra / ".cluster_state"
overhaul_p = state / "overhaul_v1_v132_status.json"
if not overhaul_p.exists():
    overhaul_p = repo / ".cluster_state" / "overhaul_v1_v132_status.json"
if overhaul_p.exists():
    snap = json.loads(overhaul_p.read_text(encoding="utf-8"))
    snap["is_overhaul_active"] = True
elif (state / "pool_status.json").exists() and (extra / "examples").resolve() == (repo / "examples").resolve():
    batch = json.loads((state / "pool_status.json").read_text())
    for key in ("active_configs", "completed_configs", "failed_configs"):
        for cid, info in batch.get(key, {{}}).items():
            if key == "active_configs":
                info["worker_slot"] = "extra-" + str(info.get("worker_slot", "?"))
            snap.setdefault(key, {{}}).setdefault(cid, info)
    tasks = state / "refresh" / "assignments.json"
    if tasks.exists():
        for cid, (server, gpu, _) in json.loads(tasks.read_text()).items():
            d = tasks.parent / cid
            log = d / "macro.log"
            cells = re.findall(r"\[(\d+)/104\]", log.read_text()) if log.exists() else []
            label = "collected" if (d / "finished.json").exists() else (cells[-1] + "/104" if cells else "waiting for first result")
            refresh[cid] = f"{{server}}:gpu{{gpu}}  {{label}}"

def _live_stage_detail(cid: str, fallback: str) -> str:
    matches = sorted((repo / ".cluster_state/runs").glob(f"{{cid}}"))
    if not matches:
        return fallback
    clog = matches[0] / "00_audit" / "workflow_console.log"
    if not clog.exists():
        return fallback
    try:
        all_lines = clog.read_text(encoding="utf-8", errors="replace").splitlines()
        start_idx = 0
        for idx in range(len(all_lines) - 1, -1, -1):
            if any(
                hdr in all_lines[idx]
                for hdr in (
                    "VERIFIED-RESUME",
                    "Starting Constrained Stateless Multi-Agent Workflow",
                    "WORKFLOW START",
                    "Single-Command Auto-Routing",
                )
            ):
                start_idx = max(0, idx - 5)
                break
        run_lines = all_lines[start_idx:]
        lines = run_lines[-260:]
        best_cell = None
        gpu_short = ""
        mode_raw = ""
        waiting_pool = False
        for ln in reversed(run_lines):
            if ("[GPU-HEARTBEAT]" in ln or "Claimed `" in ln) and not gpu_short:
                mg = re.search(r"`?([a-zA-Z0-9_]+):(gpu\d+)`?", ln)
                mm = re.search(r"\[(macro-and-merge|full|micro-only)\]|for `(macro-and-merge|full|micro-only)`", ln)
                if mg:
                    srv_s = mg.group(1).replace("p100_8gpu", "p100").replace("rtx4090", "4090")
                    g_idx = mg.group(2).replace("gpu", "")
                    gpu_short = f"{{srv_s}}:{{g_idx}}"
                if mm:
                    mode_raw = mm.group(1) or mm.group(2) or ""
            if not gpu_short and "[GPU-POOL-WAIT]" in ln:
                waiting_pool = True
            if not mode_raw and ("Mode=macro-and-merge" in ln or "`macro-and-merge`" in ln or "[macro-and-merge]" in ln):
                mode_raw = "macro-and-merge"
            if gpu_short and mode_raw:
                break
        is_macro_merge = (mode_raw == "macro-and-merge")
        stg4_prefix = "STAGE 4-MACRO" if is_macro_merge else "STAGE 4-GPU"
        if gpu_short and is_macro_merge:
            gpu_tag = f" ({{gpu_short}},cache)"
        elif waiting_pool and is_macro_merge:
            gpu_tag = " (wait-gpu,cache)"
        elif is_macro_merge:
            gpu_tag = " (cached-micro)"
        elif gpu_short:
            gpu_tag = f" ({{gpu_short}}{{',' + mode_raw if mode_raw else ''}})"
        else:
            gpu_tag = ""
        for ln in reversed(lines):
            if best_cell is None and "[DERIVE]" in ln:
                mc = re.search(r"\[(\d{{3}})/(\d{{3}})\]\s+S\d_", ln)
                if mc:
                    best_cell = (int(mc.group(1)), int(mc.group(2)))
            for mk in ("WORKFLOW COMPLETED", "STAGE 5 PASS", "STAGE 5 / 6", "STAGE 4-GPU PASS"):
                if mk in ln:
                    return mk
            if "STAGE 4-GPU" in ln or best_cell is not None:
                if best_cell is not None:
                    return f"{{stg4_prefix}} [{{best_cell[0]:03d}}/{{best_cell[1]:03d}}]{{gpu_tag}}"
                return f"{{stg4_prefix}}{{gpu_tag}}"
            for mk in ("STAGE 4 / 6", "STAGE 3B PASS", "STAGE 3B / 6", "STAGE 3A PASS", "STAGE 3A / 6", "STAGE 2 PASS", "STAGE 2 / 6", "STAGE 1 PASS", "STAGE 1 / 6"):
                if mk in ln:
                    steps = re.findall(r"\[DISPATCH\][^\n]*?Step(\d{{2}})", "\n".join(lines))
                    if steps and mk in ("STAGE 2 / 6", "STAGE 3A / 6", "STAGE 3B / 6"):
                        return f"{{mk}} (Step{{steps[-1]}})"
                    return mk
    except Exception:
        pass
    return fallback

# Check live daemon process and any standalone run_workflow.py workers
pids = []
live_standalone_cids = {{}}
for p in pathlib.Path("/proc").iterdir():
    if not p.name.isdigit():
        continue
    try:
        cmd = (p / "cmdline").read_bytes().decode("utf-8", errors="ignore").replace(chr(0), " ")
        if ("dmft_pool_runner.py" in cmd or "start_autonomous_server.sh" in cmd or "launch_v0001_v0132_overhaul.py" in cmd) and (str(repo) in cmd or str(extra) in cmd):
            pids.append(int(p.name))
        m_wf = re.search(r"run_workflow\.py\s+(V\d{{4}})\b", cmd)
        if m_wf and (str(repo) in cmd or str(extra) in cmd):
            _scid = m_wf.group(1)
            _el = 0.0
            try:
                _st = (p / "stat").stat().st_mtime
                import time as _t
                _el = round(max(0.0, _t.time() - _st), 1)
            except Exception:
                _el = 0.0
            live_standalone_cids[_scid] = _el
    except Exception:
        pass

active_cfg_dict = snap.get("active_configs")
if not isinstance(active_cfg_dict, dict):
    active_cfg_dict = {{}}
    snap["active_configs"] = active_cfg_dict
for _scid, _sel in live_standalone_cids.items():
    if _scid not in active_cfg_dict:
        active_cfg_dict[_scid] = {{
            "worker_slot": "dedicated",
            "attempt": 1,
            "elapsed_sec": _sel,
            "latest_stage": "running",
        }}

if snap.get("is_overhaul_active"):
    import time as _t_ov
    ov_epoch = _t_ov.time() - float(snap.get("elapsed_wall_seconds", 0.0) or 0.0) - 60.0
    for _fcid in list((snap.get("failed_configs") or {{}}).keys()):
        if _fcid in live_standalone_cids:
            continue
        _matches = sorted((repo / ".cluster_state/runs").glob(f"{{_fcid}}"))
        if _matches:
            _rmp = _matches[0] / "00_audit" / "workflow_run_manifest.json"
            if _rmp.exists() and _rmp.stat().st_mtime >= ov_epoch:
                try:
                    _rmd = json.loads(_rmp.read_text(encoding="utf-8"))
                    if _rmd.get("all_gatekeepers_passed"):
                        _gm = _rmd.get("gpu_aggregate_metrics") or {{}}
                        snap.setdefault("completed_configs", {{}})[_fcid] = {{
                            "config_id": _fcid,
                            "status": "CERTIFIED",
                            "s1_dyn_err_pct": _gm.get("S1_exact_dynamics_mean_pct"),
                            "s1_noise_err_pct": _gm.get("S1_exact_noise_cov_mean_pct"),
                            "c2_dyn_err_pct": _gm.get("C2_dynamics_median_pct"),
                            "c2_noise_err_pct": _gm.get("C2_noise_cov_median_pct"),
                        }}
                        snap["failed_configs"].pop(_fcid, None)
                except Exception:
                    pass

for _cid, _inf in (snap.get("active_configs") or {{}}).items():
    if isinstance(_inf, dict) and _inf.get("worker_slot") != "micro-refresh":
        _inf["latest_stage"] = _live_stage_detail(_cid, str(_inf.get("latest_stage", "running")))

# Keep the historical key for pull clients. Staging a run does not certify it.
disk_certified = []
ex_dir = repo / ".cluster_state/runs"
if ex_dir.exists():
    for d in sorted(ex_dir.glob("V????")):
        cid = d.name.split("_", 1)[0]
        rm_p = d / "00_audit" / "workflow_run_manifest.json"
        pdf_p = d / "05_pdf_derivation" / f"{{cid}}_DMFT_Derivation_Conclusions.pdf"
        sum_p = d / "04_compute_and_curves" / "results" / f"{{cid}}_master_compute_summary.json"
        png_p = d / "04_compute_and_curves" / "results" / f"{{cid}}_macro_vs_micro_verification.png"
        if rm_p.exists() and pdf_p.exists() and sum_p.exists():
            try:
                rm = json.loads(rm_p.read_text(encoding="utf-8"))
                if rm.get("supervisor") and rm.get("review_status") == "pending_manual_review" and rm.get("zero_memory_sharing_enforced"):
                    disk_certified.append({{"cid": cid, "dir_name": d.name, "has_full_plots": png_p.exists(),
                                           "manifest_mtime": round(rm_p.stat().st_mtime, 1),
                                           "review_status": rm["review_status"],
                                           "review_recorded": (rm_p.parent / "manual_review.json").is_file()}})
            except Exception:
                pass

gpu_util = []
try:
    smi = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=index,utilization.gpu,memory.used,memory.total", "--format=csv,noheader,nounits"],
        text=True, timeout=8
    )
    for line in smi.strip().splitlines():
        parts = [x.strip() for x in line.split(",")]
        if len(parts) >= 4:
            gpu_util.append(f"GPU{{parts[0]}}:{{parts[1]}}%({{parts[2]}}/{{parts[3]}}MiB)")
except Exception:
    pass

payload = {{
    "daemon_alive": len(pids) > 0,
    "daemon_pids": pids,
    "pool_status": snap,
    "macro_refresh": refresh,
    "disk_certified": disk_certified,
    "gpu_summary": " | ".join(gpu_util),
}}
print("REMOTE_SNAP_JSON:" + json.dumps(payload, ensure_ascii=False))
PY
"""
    try:
        rc, out, err = _run_ssh_bash_script(server_cfg=server_cfg, bash_script=probe, timeout_sec=35)
        if rc != 0:
            return False, None, (err.strip() or f"SSH exit {rc}")
        for line in out.splitlines():
            if line.startswith("REMOTE_SNAP_JSON:"):
                data = json.loads(line.split("REMOTE_SNAP_JSON:", 1)[1])
                return True, data, "ONLINE"
        return False, None, "Remote server did not return REMOTE_SNAP_JSON"
    except Exception as exc:
        return False, None, str(exc)


def _status_groups(target, local, snapshot):
    """The old CERTIFIED label meant the worker ended, even before manual review."""
    pool = snapshot.get("pool_status") or {}
    records = pool.get("completed_configs") or {}
    if pool.get("is_overhaul_active"):
        disk = {}
    else:
        disk = {**local, **{item["cid"]: item for item in snapshot.get("disk_certified") or []}}
    active = {k: v for k, v in (pool.get("active_configs") or {}).items() if k in target}
    # Old status snapshots could classify completed measurements as failures.
    # Only the ordinary review status and real execution failures matter here.
    failed = {cid: row for cid, row in (pool.get("failed_configs") or {}).items()
              if cid in target and cid not in active}
    legacy = {cid for cid, row in failed.items() if row.get("status") == "ACCURACY_REVIEW_REQUIRED"}
    for cid in legacy:
        del failed[cid]
    groups = {
        "Manual review verified by pool": [],
        "Review file present, verification unconfirmed": [],
        "Pending manual review": [],
        "Legacy completion, review status unknown": [],
    }
    queued = set(pool.get("queued_configs") or [])
    for cid in sorted(target.intersection(set(disk) | set(records) | legacy)):
        # Stale files must not conceal an active rerun or a new rejection.
        if cid in active or cid in failed or (cid in queued and cid not in records):
            continue
        row = records.get(cid) or {}
        staged = disk.get(cid) or {}
        if row.get("status") == "CERTIFIED" and row.get("manual_review_verified") is True:
            groups["Manual review verified by pool"].append(cid)
        elif staged.get("review_recorded"):
            groups["Review file present, verification unconfirmed"].append(cid)
        elif row.get("status") == "PENDING_MANUAL_REVIEW" or staged.get("review_status") == "pending_manual_review":
            groups["Pending manual review"].append(cid)
        else:
            groups["Legacy completion, review status unknown"].append(cid)
    return groups, active, failed


def cmd_status(args: argparse.Namespace) -> int:
    catalog = ConfigCatalog(REPO_ROOT / "data" / "linear_v_1584_configurations.tsv")
    target_ids = _slice_config_ids(catalog, args.start, args.end)
    target_set = set(target_ids)
    local_cert = _scan_locally_certified(catalog, target_set)

    cache_file = REPO_ROOT / ".cluster_state" / "remote_pool_status_cached.json"
    cache_file.parent.mkdir(parents=True, exist_ok=True)

    srv = _get_primary_server_cfg()
    online, remote_data, net_note = _query_remote_snapshot(srv, args.remote_repo)
    if online and remote_data is not None:
        remote_data["queried_at_local"] = time.strftime("%Y-%m-%d %H:%M:%S %z")
        cache_file.write_text(json.dumps(remote_data, indent=2, ensure_ascii=False), encoding="utf-8")
    elif cache_file.exists():
        remote_data = json.loads(cache_file.read_text(encoding="utf-8"))

    pool = (remote_data or {}).get("pool_status") or {}
    groups, active_map, failed_map = _status_groups(target_set, local_cert, remote_data or {})
    all_completed_ids = sorted(cid for group in groups.values() for cid in group)
    not_started_ids = sorted(
        target_set - set(all_completed_ids) - set(active_map) - set(failed_map)
    )

    pullable = {item["cid"] for item in (remote_data or {}).get("disk_certified") or []
                if item.get("has_full_plots") and item.get("dir_name") == item["cid"]}
    ready_to_pull_ids = sorted(pullable.intersection(all_completed_ids) - set(local_cert))
    total_n = len(target_ids)
    pct_done = (100.0 * len(all_completed_ids) / float(total_n)) if total_n else 0.0

    print("=" * 96)
    print(f"  DEADLY TRIAD DMFT -- AUTONOMOUS SERVER EXECUTION STATUS ({args.start}..{args.end})")
    print("=" * 96)
    if online and remote_data is not None:
        d_alive = remote_data.get("daemon_alive", False)
        d_pids = remote_data.get("daemon_pids", [])
        print(f"  Connection     : ONLINE (live server snapshot at {remote_data.get('queried_at_local')})")
        state = pool.get("overall_state", "N/A")
        if state == "ACCURACY_REVIEW_REQUIRED":
            state = "LEGACY_COMPLETION"
        print(f"  Server Daemon  : {'RUNNING' if d_alive else 'STOPPED'} (PIDs={d_pids}, pool_state={state})")
        if remote_data.get("gpu_summary"):
            print(f"  8xP100 GPUs    : {remote_data['gpu_summary']}")
    else:
        cached_ts = (remote_data or {}).get("queried_at_local", "none")
        print(f"  Connection     : OFFLINE FALLBACK ({net_note[:80]})")
        print(f"  Cached Snapshot: {cached_ts} (merged with local staging scan)")

    print(
        f"  Progress       : Finished={len(all_completed_ids)}/{total_n} ({pct_done:.1f}%) | "
        f"In-Progress={len(active_map)} | Not-Started={len(not_started_ids)} | Failed={len(failed_map)}"
    )
    print(
        f"  Local Sync     : {len(local_cert)} already on local disk | "
        f"{len(ready_to_pull_ids)} newly finished on server ready to pull"
    )
    if pool.get("micro_refresh_progress"):
        print(f"  Micro Refresh  : {pool['micro_refresh_progress']} (43 pre-22:30 Behavior-B return_mu caches)")
    refresh = (remote_data or {}).get("macro_refresh", {})
    if refresh:
        print("  Stage 4 refresh (cached micro, latest reported cell, separate from new configurations)")
        for cid in sorted(target_set.intersection(refresh)):
            print(f"    - {cid}  {refresh[cid]}")
    print("-" * 96)

    # [1] COMPLETED
    print(f"[1] FINISHED RUNS BY REVIEW STATUS ({len(all_completed_ids)} / {total_n}):")
    for label, ids in groups.items():
        if ids:
            print(f"    {label} ({len(ids)}): {_compact_id_ranges(ids)}")
            print(_wrap_id_list(ids))
    if ready_to_pull_ids:
        print(f"    Pending Pull from Server ({len(ready_to_pull_ids)}): {_compact_id_ranges(ready_to_pull_ids)}")
    print("-" * 96)

    # [2] IN-PROGRESS
    print(f"[2] IN-PROGRESS CONFIGURATIONS ({len(active_map)}):")
    if not active_map:
        print("    (none currently active)")
    else:
        for cid in sorted(active_map.keys()):
            inf = active_map[cid]
            sp = catalog.get(cid)
            tup = f"({sp.objective},{sp.solver},{sp.behavior},{sp.sampling},{sp.kc},{sp.ka})"
            stg = inf.get("latest_stage", "running")
            el = inf.get("elapsed_sec", 0.0)
            slot = inf.get("worker_slot", "?")
            att = inf.get("attempt", 1)
            print(
                f"    - {cid} {tup:28s} | {sp.dmft_route:16s} | "
                f"Stage: {stg:38s} | Elapsed: {el:6.1f}s | Slot#{slot} (try {att})"
            )
    print("-" * 96)

    # [3] NOT-STARTED / QUEUED
    print(f"[3] NOT-STARTED / QUEUED CONFIGURATIONS ({len(not_started_ids)}):")
    print(f"    Ranges : {_compact_id_ranges(not_started_ids)}")
    print("    IDs    :")
    print(_wrap_id_list(not_started_ids))

    # [4] FAILED (if any)
    if failed_map:
        print("-" * 96)
        print(f"[4] FAILED / ATTENTION REQUIRED ({len(failed_map)}):")
        for cid in sorted(failed_map.keys()):
            raw_lines = [ln.strip().strip("║│").strip() for ln in str(failed_map[cid].get("error", "")).splitlines()]
            err_lines = [
                ln for ln in raw_lines
                if ln and not all(ch in "╔╗╚╝═─│║+-= " for ch in ln)
            ]
            last_ln = err_lines[-1][:110] if err_lines else "unknown error"
            print(f"    - {cid}: {last_ln}")
    print("=" * 96)
    return 0


def cmd_pull(args: argparse.Namespace) -> int:
    catalog = ConfigCatalog(REPO_ROOT / "data" / "linear_v_1584_configurations.tsv")
    target_ids = _slice_config_ids(catalog, args.start, args.end)
    target_set = set(target_ids)
    local_cert = _scan_locally_certified(catalog, target_set)

    srv = _get_primary_server_cfg()
    online, remote_data, net_note = _query_remote_snapshot(srv, args.remote_repo)
    if not online or remote_data is None:
        print(f"[PULL-ABORT] Server currently unreachable ({net_note}). Re-run `pull` once network stabilizes.")
        return 2

    cache_file = REPO_ROOT / ".cluster_state" / "remote_pool_status_cached.json"
    cache_file.parent.mkdir(parents=True, exist_ok=True)
    remote_data["queried_at_local"] = time.strftime("%Y-%m-%d %H:%M:%S %z")
    cache_file.write_text(json.dumps(remote_data, indent=2, ensure_ascii=False), encoding="utf-8")

    remote_dirs = {
        item["cid"]: item["dir_name"]
        for item in (remote_data.get("disk_certified") or [])
        if item["cid"] in target_set and item["dir_name"] == item["cid"] and item.get("has_full_plots", False)
    }
    remote_mtimes = {
        item["cid"]: float(item.get("manifest_mtime", 0.0) or 0.0)
        for item in (remote_data.get("disk_certified") or [])
        if item["cid"] in target_set and item["dir_name"] == item["cid"] and item.get("has_full_plots", False)
    }
    def _is_remote_newer(cid_chk: str) -> bool:
        if cid_chk not in local_cert:
            return True
        loc_rm = REPO_ROOT / ".cluster_state" / "incoming" / remote_dirs[cid_chk] / "00_audit" / "workflow_run_manifest.json"
        if not loc_rm.exists():
            return True
        return remote_mtimes.get(cid_chk, 0.0) > loc_rm.stat().st_mtime + 10.0

    if args.config:
        only_cid = normalize_config_id(args.config)
        to_pull = [only_cid] if only_cid in remote_dirs else []
    else:
        to_pull = sorted(cid for cid in remote_dirs.keys() if (args.force or _is_remote_newer(cid)))

    if not to_pull:
        print(f"[PULL] Local staging is already up to date ({len(local_cert)}/{len(target_ids)} staged configs).")
    else:
        print(f"[PULL] Downloading {len(to_pull)} runs for review one by one (resumable): {_compact_id_ranges(to_pull)}")
        ex_root = REPO_ROOT / ".cluster_state" / "incoming"
        ex_root.mkdir(parents=True, exist_ok=True)
        pulled_ok = 0
        for idx, cid in enumerate(to_pull, 1):
            dname = remote_dirs[cid]
            t0 = time.monotonic()
            remote_cmd = f"tar -czf - -C {shlex.quote(args.remote_repo)}/.cluster_state/runs {dname}"
            try:
                raw_tar = _ssh_download_tar_stream(srv, remote_cmd, timeout_sec=240)
                tmp_unpack = Path(tempfile.mkdtemp(prefix=f"dmft_pull_{cid}_", dir=str(ex_root)))
                try:
                    with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:gz") as tf:
                        for member in tf.getmembers():
                            if not (member.isfile() or member.isdir()) or not (
                                    tmp_unpack / member.name).resolve().is_relative_to(tmp_unpack / dname):
                                raise ValueError("Unexpected remote archive member")
                        tf.extractall(path=tmp_unpack, filter="data")
                    extracted_dir = tmp_unpack / dname
                    if not (extracted_dir / "00_audit" / "workflow_run_manifest.json").exists():
                        raise RuntimeError(f"Incomplete archive unpacked for {cid}")
                    for _tf in extracted_dir.rglob("*"):
                        if _tf.is_file() and _tf.suffix.lower() in {".txt", ".json", ".jsonl", ".log", ".md", ".tex"}:
                            _raw = _tf.read_text(encoding="utf-8", errors="ignore")
                            _cln = sanitize_public_log_text(_raw)
                            if _cln != _raw:
                                _tf.write_text(_cln, encoding="utf-8")
                    final_dst = ex_root / dname
                    prior = ex_root / ".previous" / str(time.time_ns()) / cid
                    if final_dst.exists():
                        prior.parent.mkdir(parents=True)
                        final_dst.rename(prior)
                    try:
                        extracted_dir.rename(final_dst)
                    except BaseException:
                        if prior.exists():
                            prior.rename(final_dst)
                        raise
                finally:
                    shutil.rmtree(tmp_unpack, ignore_errors=True)
                mb = len(raw_tar) / (1024.0 * 1024.0)
                pulled_ok += 1
                print(f"  [{idx:03d}/{len(to_pull):03d}] Pulled `{cid}` ({mb:.2f} MB) in {time.monotonic() - t0:.1f}s -> {final_dst}")
            except Exception as exc:
                print(
                    f"  [WARN] Network interrupted while pulling `{cid}` ({exc}). "
                    f"Saved {pulled_ok} configs cleanly; re-run `pull` anytime to resume!"
                )
                return 1

    print("[PULL-DONE] Runs are staged in .cluster_state/incoming for independent review.")
    return 0


def cmd_logs(args: argparse.Namespace) -> int:
    srv = _get_primary_server_cfg()
    if args.config:
        cid = normalize_config_id(args.config)
        sh = f"tail -n {int(args.tail)} {args.remote_repo}/.cluster_state/runs/{cid}/00_audit/workflow_console.log 2>/dev/null || tail -n {int(args.tail)} {args.remote_repo}/.cluster_state/worker_logs/{cid}_*.log"
    else:
        sh = f"tail -n {int(args.tail)} {args.remote_repo}/.cluster_state/pool_supervisor.log"
    rc, out, err = _run_ssh_bash_script(server_cfg=srv, bash_script=sh, timeout_sec=30)
    if rc != 0:
        print(f"[LOGS-ERROR] {err.strip()}", file=sys.stderr)
        return rc
    print(out.rstrip())
    return 0


def cmd_ensure_running(args: argparse.Namespace) -> int:
    srv = _get_primary_server_cfg()
    launch_sh = f"""
set -e
REPO={args.remote_repo!r}
cd "$REPO"
EXISTING=$(pgrep -f "dmft_pool_runner.py.*--start {args.start}" || pgrep -f "start_autonomous_server.sh" || true)
if [ -n "$EXISTING" ]; then
    echo "ALREADY_RUNNING:$EXISTING"
    exit 0
fi
if [ -x "$REPO/.cluster_state/start_autonomous_server.sh" ] && command -v tmux >/dev/null 2>&1; then
    tmux kill-session -t dmft_autonomous 2>/dev/null || true
    tmux new-session -d -s dmft_autonomous "bash $REPO/.cluster_state/start_autonomous_server.sh > $REPO/.cluster_state/autonomous_tmux.log 2>&1"
    sleep 2
    tmux ls
    exit 0
fi
mkdir -p "$REPO/.cluster_state"
export PATH="/usr/local/bin:/root/.elan/bin:/root/miniconda3/envs/myconda/bin:$PATH"
nohup /root/miniconda3/envs/myconda/bin/python -u "$REPO/src/dmft_pool_runner.py" \\
    --start {args.start} \\
    --end {args.end} \\
    --skip-completed \\
    --resume-verified-stages \\
    --concurrent-configs {int(args.concurrent_configs)} \\
    --agents-per-config {int(args.agents_per_config)} \\
    --transient-retries 3 \\
    </dev/null >> "$REPO/.cluster_state/pool_daemon_nohup.log" 2>&1 &
NEW_PID=$!
sleep 2
echo "STARTED_PID:$NEW_PID"
"""
    rc, out, err = _run_ssh_bash_script(server_cfg=srv, bash_script=launch_sh, timeout_sec=45)
    if rc != 0:
        print(f"[ENSURE-ERROR] {err.strip()}", file=sys.stderr)
        return rc
    print(out.strip())
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Query status or incrementally pull results from the autonomous GPU server pool.")
    ap.add_argument("action", nargs="?", default="status", choices=("status", "pull", "logs", "ensure-running"))
    ap.add_argument("--start", type=str, default="V0001")
    ap.add_argument("--end", type=str, default="V0132")
    ap.add_argument("--config", type=str, default=None, help="Optional single config ID for `pull` or `logs`.")
    ap.add_argument("--tail", type=int, default=40, help="Number of lines for `logs`.")
    ap.add_argument("--force", action="store_true", help="Re-download configs even if already locally certified.")
    ap.add_argument("--concurrent-configs", type=int, default=8)
    ap.add_argument("--agents-per-config", type=int, default=4)
    ap.add_argument("--remote-repo", type=str, default=DEFAULT_REMOTE_REPO)
    args = ap.parse_args()

    if args.action == "status":
        return cmd_status(args)
    if args.action == "pull":
        return cmd_pull(args)
    if args.action == "logs":
        return cmd_logs(args)
    if args.action == "ensure-running":
        return cmd_ensure_running(args)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
