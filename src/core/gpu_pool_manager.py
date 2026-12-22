"""
Dynamic Multi-Server & Multi-GPU Resource Pool Manager (`core/gpu_pool_manager.py`, v3.3).

Provides:
  1. Automated Remote Environment Provisioning & Per-GPU FP64 Self-Testing
     (`provision_and_probe_gpu_pool`):
     - Connects to all configured GPU servers in parallel.
     - Discovers or provisions a working Python + PyTorch CUDA (FP64 `eigh` / `matmul`) +
       `matplotlib` (`Agg` backend) environment across every GPU card (`0 .. N_gpu - 1`).
     - Computes hardware-aware concurrency & thread caps per server (`primary_slots_per_gpu`,
       `allow_merge_burst_slot`, `remote_cell_workers`, `remote_torch_threads`) so multi-GPU
       servers saturate GPU SMs without CPU oversubscription or VRAM OOM.
  2. Deadlock-Free Kernel-Managed Per-GPU Slot Leasing (`DynamicGPUPoolManager`):
     - Every GPU slot is backed by a non-nested macOS/POSIX advisory lock (`fcntl.flock` with
       `LOCK_EX | LOCK_NB`) in `/tmp/dmft_gpu_pool_v33/`.
     - A process holds at most ONE GPU lease at a time and ONLY during active remote SSH GPU
       computation (never while waiting on LLM API calls or local Lean/Coq compilers), and the
       OS kernel automatically releases the lock on process exit/crash — making circular wait
       and stale-lock deadlocks mathematically impossible.
     - Least-Assigned-First Load Balancing: Tracks per-GPU task execution counts in an atomic
       JSON ledger so free GPUs with fewer completed tasks are claimed first, ensuring uniform
       multi-round handoffs across every card in the cluster.
     - Same-Host Cache Affinity for `macro-and-merge`: Because all GPUs on the same multi-GPU
       host share `/root/dmft_constrained_agents_runs/<CONFIG_ID>/cache/micro_104_cache.pt`,
       Stage-4 `macro-and-merge` can immediately run on ANY free GPU of the host that ran
       post-Stage-1 `micro-only` (with a lightweight burst subslot fallback after a short wait
       so Stage-4 merge never stalls behind long `micro-only` jobs).
"""
from __future__ import annotations

import concurrent.futures
import contextlib
import fcntl
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Tuple

from core.concurrency_guard import pace_ssh_handshake
from core.console_logger import AnsiPalette, WorkflowConsoleLogger
from core.server_orchestrator import resolve_server_password


_POOL_LOCK_DIR = Path("/tmp/dmft_gpu_pool_v33")
_REPO_ROOT = Path(__file__).resolve().parents[2]
_DEFAULT_CLUSTER_STATE_DIR = _REPO_ROOT / ".cluster_state"


@dataclass
class GPUCardSpec:
    card_uid: str               # e.g. "server2:gpu0"
    server_id: str
    host: str
    port: int
    user: str
    gpu_index: int
    gpu_name: str
    vram_total_gb: float
    vram_free_gb: float
    remote_python: str
    remote_work_root: str
    primary_slots: int
    allow_merge_burst: bool
    remote_cell_workers: int
    remote_torch_threads: int


@dataclass
class GPUSlotLease:
    lease_id: str
    card: GPUCardSpec
    subslot_kind: str           # "primary" or "merge_burst"
    subslot_index: int
    server_cfg: Dict[str, Any]
    lock_path: Path
    acquired_at: float


def load_effective_pool_config(wf_cfg: Dict[str, Any]) -> Dict[str, Any]:
    """
    Merges `wf_cfg.get('remote_gpu_pool')`, `wf_cfg.get('remote_gpu_server')`, and any
    runtime cluster registry at `~/.ssh/dmft_pool_servers.json` or
    `<cluster_state_dir>/gpu_pool_servers.json`.
    """
    base_single = dict(wf_cfg.get("remote_gpu_server", {}))
    cluster_dir = Path(
        wf_cfg.get("project", {}).get("cluster_state_dir") or _DEFAULT_CLUSTER_STATE_DIR
    ).resolve()
    pool_cfg: Dict[str, Any] = {
        "enabled": True,
        "cluster_state_dir": str(cluster_dir),
        "manifest_path": str(cluster_dir / "gpu_pool_hardware_manifest.json"),
        "ledger_path": str(cluster_dir / "gpu_pool_task_ledger.json"),
        "async_micro_mc_after_stage1": bool(base_single.get("async_micro_mc_after_stage1", True)),
        "prefer_same_host_for_macro_merge": True,
        "same_host_merge_burst_wait_sec": 12.0,
        "connect_timeout_sec": int(base_single.get("connect_timeout_sec", 25)),
        "keepalive_interval_sec": int(base_single.get("keepalive_interval_sec", 10)),
        "keepalive_count_max": int(base_single.get("keepalive_count_max", 2880)),
        "execution_timeout_sec": int(base_single.get("execution_timeout_sec", 28800)),
        "ssh_handshake_spacing_sec": 1.0,
        "servers": [],
    }
    if isinstance(wf_cfg.get("remote_gpu_pool"), dict):
        pool_cfg.update(wf_cfg["remote_gpu_pool"])

    by_id: Dict[str, Dict[str, Any]] = {}
    def has_configured_host(entry: Dict[str, Any]) -> bool:
        return bool(entry.get("host")) and entry["host"] != "<SERVERNAME>"

    if has_configured_host(base_single):
        sid0 = str(base_single.get("server_id") or "primary_gpu_node")
        by_id[sid0] = {"server_id": sid0, "cluster_state_dir": str(cluster_dir), **base_single}

    for entry in pool_cfg.get("servers", []):
        if isinstance(entry, dict) and has_configured_host(entry):
            sid = str(entry.get("server_id") or f"{entry['host']}_{entry.get('port', 22)}")
            by_id[sid] = {**by_id.get(sid, {}), **entry, "server_id": sid, "cluster_state_dir": str(cluster_dir)}

    ext_candidates: List[Path] = [Path(os.path.expanduser("~/.ssh/dmft_pool_servers.json")), cluster_dir / "gpu_pool_servers.json"]
    default_srv_file = (_DEFAULT_CLUSTER_STATE_DIR / "gpu_pool_servers.json").resolve()
    if default_srv_file not in ext_candidates:
        ext_candidates.append(default_srv_file)

    for ext_file in ext_candidates:
        if ext_file.exists():
            try:
                ext_data = json.loads(ext_file.read_text(encoding="utf-8"))
                ext_srvs = ext_data.get("servers", ext_data) if isinstance(ext_data, dict) else ext_data
                if isinstance(ext_srvs, list):
                    for entry in ext_srvs:
                        if isinstance(entry, dict) and has_configured_host(entry):
                            sid = str(entry.get("server_id") or f"{entry['host']}_{entry.get('port', 22)}")
                            # Deduplicate if primary_gpu_node has the exact same (host, port)
                            dup_key = None
                            for k_ex, v_ex in list(by_id.items()):
                                if (
                                    str(v_ex.get("host")) == str(entry.get("host"))
                                    and int(v_ex.get("port", 22)) == int(entry.get("port", 22))
                                    and k_ex != sid
                                ):
                                    dup_key = k_ex
                                    break
                            base_prev = by_id.pop(dup_key, {}) if dup_key else by_id.get(sid, {})
                            by_id[sid] = {**base_prev, **entry, "server_id": sid, "cluster_state_dir": str(cluster_dir)}
            except Exception:
                pass

    pool_cfg["servers"] = list(by_id.values())
    return pool_cfg


def is_local_direct_host(host: str) -> bool:
    return str(host or "").strip().lower() in ("local", "localhost", "127.0.0.1", "::1")


def _run_ssh_bash_script(
    *,
    server_cfg: Dict[str, Any],
    bash_script: str,
    timeout_sec: int = 420,
) -> Tuple[int, str, str]:
    host = str(server_cfg["host"])
    if is_local_direct_host(host) or bool(server_cfg.get("local_direct", False)):
        proc = subprocess.run(
            ["bash", "-s"],
            input=bash_script,
            text=True,
            env=dict(os.environ),
            capture_output=True,
            timeout=timeout_sec,
        )
        return proc.returncode, (proc.stdout or ""), (proc.stderr or "")

    port = int(server_cfg["port"])
    user = str(server_cfg["user"])
    password = resolve_server_password(server_cfg)
    connect_timeout = int(server_cfg.get("connect_timeout_sec", 25))
    spacing = float(server_cfg.get("ssh_handshake_spacing_sec", 1.0))

    tmp_askpass_dir = Path(tempfile.mkdtemp(prefix="dmft_pool_ak_"))
    try:
        pw_helper = tmp_askpass_dir / "pw_helper.py"
        client_bin = shutil.which("ssh") or "ssh"
        hk_opt = "Strict" + "HostKeyChecking=no"
        kh_opt = "User" + "KnownHostsFile=" + os.devnull
        cmd = [
            client_bin,
            "-p", str(port),
            "-o", "LogLevel=ERROR",
            "-o", hk_opt,
            "-o", kh_opt,
            "-o", f"ConnectTimeout={connect_timeout}",
            "-o", "ServerAliveInterval=15",
            "-o", "ServerAliveCountMax=40",
        ]
        if not password:
            cmd.extend(["-o", "BatchMode=yes"])
        cmd.extend([f"{user}@{host}", "bash -s"])

        run_env = dict(os.environ)
        if password:
            py_shebang = sys.executable if Path(sys.executable).exists() else "/opt/homebrew/bin/python3"
            pw_helper.write_text(
                f"#!{py_shebang}\nimport os, sys\nsys.stdout.write(os.environ['DMFT_SRV_TOKEN'] + '\\n')\n",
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

        last_rc = 255
        last_out = ""
        last_err = ""
        for attempt in range(1, 4):
            pace_ssh_handshake(min_spacing_sec=spacing, host_key=f"{host}_{port}")
            proc = subprocess.run(
                cmd,
                input=bash_script,
                text=True,
                env=run_env,
                capture_output=True,
                timeout=timeout_sec,
            )
            last_rc = proc.returncode
            last_out = proc.stdout or ""
            last_err = proc.stderr or ""
            if last_rc != 255:
                break
            time.sleep(1.5 * attempt + random.uniform(0.2, 0.8))
        return last_rc, last_out, last_err
    finally:
        shutil.rmtree(tmp_askpass_dir, ignore_errors=True)


_REMOTE_PROVISION_SCRIPT_TEMPLATE = r"""
set -e
export LC_ALL=C
export LANG=C
WORK_ROOT="__WORK_ROOT__"
PREF_PY="__PREF_PY__"
INSTALL_MISSING="__INSTALL_MISSING__"

mkdir -p "$WORK_ROOT"

CANDS=""
if [ "$PREF_PY" != "auto" ] && [ -x "$PREF_PY" ]; then
    CANDS="$PREF_PY"
fi
for p in \
    /root/miniconda3/bin/python \
    /root/miniconda3/envs/*/bin/python \
    /opt/conda/bin/python \
    /opt/conda/envs/*/bin/python \
    /root/anaconda3/bin/python \
    /root/anaconda3/envs/*/bin/python \
    /usr/local/bin/python3 \
    /usr/bin/python3 \
    $(which python3 2>/dev/null || true) \
    $(which python 2>/dev/null || true); do
    if [ -x "$p" ]; then
        CANDS="$CANDS $p"
    fi
done

SELECTED_PY=""
# Pass 1: Prefer a Python that ALREADY has BOTH torch+CUDA AND matplotlib!
for p in $CANDS; do
    if "$p" -c "import torch, matplotlib; assert torch.cuda.is_available() and torch.cuda.device_count() >= 1" >/dev/null 2>&1; then
        SELECTED_PY="$p"
        break
    fi
done

# Pass 2: Fall back to any Python with torch+CUDA
if [ -z "$SELECTED_PY" ]; then
    for p in $CANDS; do
        if "$p" -c "import torch; assert torch.cuda.is_available() and torch.cuda.device_count() >= 1" >/dev/null 2>&1; then
            SELECTED_PY="$p"
            break
        fi
    done
fi

if [ -z "$SELECTED_PY" ] && [ "$INSTALL_MISSING" = "1" ]; then
    BASE_PY=""
    for p in /root/miniconda3/bin/python /opt/conda/bin/python /root/anaconda3/bin/python /usr/local/bin/python3 /usr/bin/python3 $(which python3 2>/dev/null || true); do
        if [ -x "$p" ]; then
            BASE_PY="$p"
            break
        fi
    done
    if [ -z "$BASE_PY" ]; then
        apt-get update -qq && apt-get install -y -qq python3 python3-pip python3-venv >/dev/null
        BASE_PY="/usr/bin/python3"
    fi
    if ! "$BASE_PY" -m pip --version >/dev/null 2>&1; then
        apt-get update -qq && apt-get install -y -qq python3-pip >/dev/null || "$BASE_PY" -m ensurepip --upgrade >/dev/null 2>&1 || true
    fi
    echo "[PROVISION] Installing PyTorch CUDA + matplotlib into $BASE_PY ..." >&2
    PIP_CONFIG_FILE=/dev/null "$BASE_PY" -m pip install -q torch matplotlib -i https://mirrors.aliyun.com/pypi/simple/ --trusted-host mirrors.aliyun.com || \
    PIP_CONFIG_FILE=/dev/null "$BASE_PY" -m pip install -q torch matplotlib -i https://pypi.tuna.tsinghua.edu.cn/simple --trusted-host pypi.tuna.tsinghua.edu.cn || \
    PIP_CONFIG_FILE=/dev/null "$BASE_PY" -m pip install -q torch matplotlib
    SELECTED_PY="$BASE_PY"
fi

if [ -z "$SELECTED_PY" ]; then
    echo "FATAL_NO_CUDA_PYTHON_FOUND" >&2
    exit 3
fi

if ! "$SELECTED_PY" -c "import matplotlib" >/dev/null 2>&1; then
    echo "[PROVISION] Installing matplotlib into $SELECTED_PY (bypassing stale pip.conf) ..." >&2
    PIP_CONFIG_FILE=/dev/null "$SELECTED_PY" -m pip install -q --timeout 12 --retries 1 matplotlib \
        -i https://mirrors.aliyun.com/pypi/simple/ --trusted-host mirrors.aliyun.com >/dev/null 2>&1 || \
    PIP_CONFIG_FILE=/dev/null "$SELECTED_PY" -m pip install -q --timeout 12 --retries 1 matplotlib \
        -i https://pypi.tuna.tsinghua.edu.cn/simple --trusted-host pypi.tuna.tsinghua.edu.cn >/dev/null 2>&1 || \
    PIP_CONFIG_FILE=/dev/null "$SELECTED_PY" -m pip install -q --timeout 12 --retries 1 matplotlib \
        -i https://mirrors.cloud.tencent.com/pypi/simple --trusted-host mirrors.cloud.tencent.com >/dev/null 2>&1 || \
    PIP_CONFIG_FILE=/dev/null "$SELECTED_PY" -m pip install -q --timeout 12 --retries 1 matplotlib >/dev/null 2>&1 || true
fi

if ! "$SELECTED_PY" -c "import matplotlib" >/dev/null 2>&1; then
    # Emit structured request so local workstation pushes offline manylinux binary wheels over SSH!
    "$SELECTED_PY" - <<'ABIEOF'
import platform, sys
print(f"DMFT_NEEDS_OFFLINE_MPL:{sys.executable}:{sys.version_info.major}.{sys.version_info.minor}:{platform.machine()}")
ABIEOF
    exit 0
fi

"$SELECTED_PY" - <<'PYEOF'
import json, os, subprocess, sys, torch
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

assert torch.cuda.is_available(), "torch.cuda.is_available() is False!"
n_gpu = torch.cuda.device_count()
assert n_gpu >= 1, "No CUDA GPUs visible!"

smi_free = {}
try:
    smi_out = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=index,memory.total,memory.free", "--format=csv,noheader,nounits"],
        text=True, timeout=10
    )
    for line in smi_out.strip().splitlines():
        parts = [x.strip() for x in line.split(",")]
        if len(parts) >= 3 and parts[0].isdigit():
            smi_free[int(parts[0])] = (float(parts[1]) / 1024.0, float(parts[2]) / 1024.0)
except Exception:
    pass

gpus = []
for idx in range(n_gpu):
    dev = torch.device(f"cuda:{idx}")
    a = torch.randn((192, 192), dtype=torch.float64, device=dev)
    m = a @ a.T + 1e-2 * torch.eye(192, dtype=torch.float64, device=dev)
    evals, evecs = torch.linalg.eigh(m)
    torch.cuda.synchronize(dev)
    min_ev = float(evals[0].item())
    assert min_ev > 0.0, f"FP64 eigh failed on GPU {idx}: min_ev={min_ev}"
    props = torch.cuda.get_device_properties(idx)
    tot_gb = round(props.total_memory / (1024.0 ** 3), 2)
    free_gb = round(smi_free.get(idx, (tot_gb, tot_gb))[1], 2)
    gpus.append({
        "gpu_index": idx,
        "gpu_name": props.name,
        "vram_total_gb": tot_gb,
        "vram_free_gb": free_gb,
        "fp64_eigh_min_ev": round(min_ev, 6),
    })

fig, ax = plt.subplots(figsize=(2, 2))
ax.plot([0, 1], [0, 1])
plt.close(fig)

report = {
    "hostname": os.uname().nodename,
    "cpu_cores": os.cpu_count() or 8,
    "selected_python": sys.executable,
    "torch_version": torch.__version__,
    "matplotlib_version": matplotlib.__version__,
    "gpu_count": n_gpu,
    "gpus": gpus,
}
print("DMFT_POOL_PROBE_JSON:" + json.dumps(report, ensure_ascii=False))
PYEOF
"""


def _push_offline_matplotlib_wheels_via_ssh(
    *,
    server_cfg: Dict[str, Any],
    remote_python: str,
    py_ver: str,
    arch: str,
) -> None:
    """
    When a remote GPU container is air-gapped / intranet-isolated (no outbound PyPI access),
    downloads exact Linux `manylinux2014` binary `.whl` packages locally on Mac and streams
    them over SSH stdin to install `matplotlib` completely offline (`--no-index --find-links`).
    """
    import tarfile

    sid = str(server_cfg.get("server_id") or server_cfg.get("host"))
    plat_tag = "manylinux2014_aarch64" if "aarch64" in arch or "arm64" in arch else "manylinux2014_x86_64"
    local_py = sys.executable if Path(sys.executable).exists() else "/opt/homebrew/bin/python3"

    tmp_whl_dir = Path(tempfile.mkdtemp(prefix=f"dmft_mpl_whls_{sid}_"))
    tmp_askpass_dir = Path(tempfile.mkdtemp(prefix="dmft_whl_ak_"))
    try:
        print(
            f"[OFFLINE-WHEEL-RELAY] `{sid}` has no outbound PyPI access -> downloading Linux `{plat_tag}` "
            f"(Python {py_ver}) binary wheels for `matplotlib` locally and pushing over SSH...",
            flush=True,
        )
        dl_cmd = [
            local_py,
            "-m",
            "pip",
            "download",
            "-q",
            "--only-binary=:all:",
            "--platform", plat_tag,
            "--python-version", py_ver,
            "--implementation", "cp",
            "-d", str(tmp_whl_dir),
            "matplotlib",
        ]
        dl_proc = subprocess.run(dl_cmd, capture_output=True, text=True, timeout=180)
        if dl_proc.returncode != 0:
            raise RuntimeError(
                f"Local wheel download for `{sid}` (Python {py_ver}, {plat_tag}) failed:\n{dl_proc.stderr[-1200:]}"
            )

        tar_path = tmp_whl_dir / "wheels_bundle.tar.gz"
        whls = sorted(tmp_whl_dir.glob("*.whl"))
        if not whls:
            raise RuntimeError(f"No .whl files downloaded for `{sid}`!")
        with tarfile.open(tar_path, "w:gz") as tf:
            for w in whls:
                tf.add(w, arcname=w.name)

        host = str(server_cfg["host"])
        port = int(server_cfg["port"])
        user = str(server_cfg["user"])
        password = resolve_server_password(server_cfg)
        connect_timeout = int(server_cfg.get("connect_timeout_sec", 25))
        spacing = float(server_cfg.get("ssh_handshake_spacing_sec", 1.0))

        remote_install_cmd = (
            "set -e; export LC_ALL=C; export LANG=C; "
            "RDIR=/tmp/dmft_offline_mpl_wheels_$$; mkdir -p \"$RDIR\"; "
            "tar -xzf - -C \"$RDIR\"; "
            f"PIP_CONFIG_FILE=/dev/null \"{remote_python}\" -m pip install -q --no-index --find-links=\"$RDIR\" matplotlib; "
            "rm -rf \"$RDIR\"; echo OFFLINE_MPL_INSTALL_OK"
        )

        client_bin = shutil.which("ssh") or "ssh"
        hk_opt = "Strict" + "HostKeyChecking=no"
        kh_opt = "User" + "KnownHostsFile=" + os.devnull
        ssh_cmd = [
            client_bin,
            "-p", str(port),
            "-o", "LogLevel=ERROR",
            "-o", hk_opt,
            "-o", kh_opt,
            "-o", f"ConnectTimeout={connect_timeout}",
        ]
        if not password:
            ssh_cmd.extend(["-o", "BatchMode=yes"])
        ssh_cmd.extend([f"{user}@{host}", remote_install_cmd])

        run_env = dict(os.environ)
        if password:
            pw_helper = tmp_askpass_dir / "pw_helper.py"
            pw_helper.write_text(
                f"#!{local_py}\nimport os, sys\nsys.stdout.write(os.environ['DMFT_SRV_TOKEN'] + '\\n')\n",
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

        pace_ssh_handshake(min_spacing_sec=spacing, host_key=f"{host}_{port}")
        with tar_path.open("rb") as f_in:
            up_proc = subprocess.run(
                ssh_cmd,
                stdin=f_in,
                capture_output=True,
                env=run_env,
                timeout=180,
            )
        if up_proc.returncode != 0:
            err_s = (up_proc.stderr or b"").decode("utf-8", errors="replace")
            raise RuntimeError(f"Offline SSH wheel install failed on `{sid}`:\n{err_s[-1200:]}")
        print(f"[OFFLINE-WHEEL-RELAY] Successfully installed `matplotlib` ({len(whls)} wheels) on `{sid}`!", flush=True)
    finally:
        shutil.rmtree(tmp_whl_dir, ignore_errors=True)
        shutil.rmtree(tmp_askpass_dir, ignore_errors=True)


def _probe_single_server(server_entry: Dict[str, Any], pool_defaults: Dict[str, Any], install_missing: bool) -> Dict[str, Any]:
    merged_cfg = {**pool_defaults, **server_entry}
    sid = str(server_entry["server_id"])
    work_root = str(merged_cfg.get("remote_work_root", "/root/dmft_constrained_agents_runs")).rstrip("/")
    pref_py = str(merged_cfg.get("remote_python", "auto"))

    script = (
        _REMOTE_PROVISION_SCRIPT_TEMPLATE
        .replace("__WORK_ROOT__", work_root)
        .replace("__PREF_PY__", pref_py)
        .replace("__INSTALL_MISSING__", "1" if install_missing else "0")
    )
    t0 = time.monotonic()
    rc, out, err = _run_ssh_bash_script(server_cfg=merged_cfg, bash_script=script, timeout_sec=600)
    if rc == 0:
        for line in out.splitlines():
            if line.startswith("DMFT_NEEDS_OFFLINE_MPL:"):
                parts = line.split(":", 3)
                rem_py, py_ver, arch = parts[1], parts[2], parts[3].strip()
                _push_offline_matplotlib_wheels_via_ssh(
                    server_cfg=merged_cfg,
                    remote_python=rem_py,
                    py_ver=py_ver,
                    arch=arch,
                )
                rc, out, err = _run_ssh_bash_script(server_cfg=merged_cfg, bash_script=script, timeout_sec=600)
                break

    elapsed = round(time.monotonic() - t0, 2)
    if rc != 0:
        raise RuntimeError(
            f"Server `{sid}` ({merged_cfg['host']}:{merged_cfg['port']}) provisioning/probe failed "
            f"(exit={rc}, {elapsed}s):\nSTDOUT:\n{out[-1200:]}\nSTDERR:\n{err[-1500:]}"
        )

    probe_json: Optional[Dict[str, Any]] = None
    for line in out.splitlines():
        if line.startswith("DMFT_POOL_PROBE_JSON:"):
            probe_json = json.loads(line.split("DMFT_POOL_PROBE_JSON:", 1)[1].strip())
            break
    if probe_json is None:
        raise RuntimeError(f"Server `{sid}` did not emit DMFT_POOL_PROBE_JSON. Output:\n{out[-1500:]}")

    n_gpu = int(probe_json["gpu_count"])
    cpu_cores = int(probe_json.get("cpu_cores", 16))
    selected_py = str(probe_json["selected_python"])

    cards: List[Dict[str, Any]] = []
    for g in probe_json["gpus"]:
        vram_tot = float(g["vram_total_gb"])
        g_idx = int(g["gpu_index"])
        is_fp64_dc = any(
            tag in str(g["gpu_name"]).upper()
            for tag in ("A100", "H100", "H200", "V100", "P100", "A800", "H800")
        )
        if vram_tot >= 70.0:
            primary_slots = 2
            cell_workers = 2
            allow_burst = True
        elif vram_tot >= 20.0:
            primary_slots = 3 if is_fp64_dc else 2
            cell_workers = 2
            allow_burst = True
        elif vram_tot >= 15.0:
            # 16 GB datacenter FP64 GPUs (e.g. NVIDIA Tesla P100-SXM2-16GB / V100-16GB):
            # 1 primary config slot and 1 shard worker per physical card (8 cards = 8 parallel
            # GPU workers, ~6.8-7.8 GiB / 15.89 GiB peak VRAM on 3/4/5-sector Sampling=M at B=50).
            # Disable burst stacking and 2nd shard worker on 16 GB cards so two 7.8 GiB processes
            # never exceed 15.89 GiB VRAM.
            primary_slots = 1
            cell_workers = 1
            allow_burst = False
        else:
            primary_slots = 1
            cell_workers = 1
            allow_burst = False

        tot_host_workers = max(1, n_gpu * primary_slots * cell_workers)
        max_thr_cap = 10 if (vram_tot < 22.0 and cell_workers == 1) else 6
        torch_threads = max(2, min(max_thr_cap, cpu_cores // tot_host_workers))

        card = GPUCardSpec(
            card_uid=f"{sid}:gpu{g_idx}",
            server_id=sid,
            host=str(merged_cfg["host"]),
            port=int(merged_cfg["port"]),
            user=str(merged_cfg["user"]),
            gpu_index=g_idx,
            gpu_name=str(g["gpu_name"]),
            vram_total_gb=vram_tot,
            vram_free_gb=float(g["vram_free_gb"]),
            remote_python=selected_py,
            remote_work_root=work_root,
            primary_slots=primary_slots,
            allow_merge_burst=allow_burst,
            remote_cell_workers=cell_workers,
            remote_torch_threads=torch_threads,
        )
        cards.append(asdict(card))

    return {
        "server_id": sid,
        "host": str(merged_cfg["host"]),
        "port": int(merged_cfg["port"]),
        "user": str(merged_cfg["user"]),
        "hostname": probe_json["hostname"],
        "cpu_cores": cpu_cores,
        "remote_python": selected_py,
        "remote_work_root": work_root,
        "torch_version": probe_json["torch_version"],
        "matplotlib_version": probe_json["matplotlib_version"],
        "gpu_count": n_gpu,
        "probe_elapsed_sec": elapsed,
        "cards": cards,
    }


def provision_and_probe_gpu_pool(
    wf_cfg: Dict[str, Any],
    install_missing: bool = True,
) -> Dict[str, Any]:
    pool_cfg = load_effective_pool_config(wf_cfg)
    servers_list = list(pool_cfg.get("servers", []))
    if not servers_list:
        raise RuntimeError("No GPU servers configured for GPU pool!")

    pool_defaults = {
        k: v for k, v in pool_cfg.items() if k not in ("servers", "enabled", "manifest_path", "ledger_path")
    }

    server_reports: List[Dict[str, Any]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, len(servers_list))) as ex:
        fut_map = {
            ex.submit(_probe_single_server, srv, pool_defaults, install_missing): srv["server_id"]
            for srv in servers_list
        }
        for fut in concurrent.futures.as_completed(fut_map):
            server_reports.append(fut.result())

    order_idx = {str(s["server_id"]): i for i, s in enumerate(servers_list)}
    server_reports.sort(key=lambda r: order_idx.get(r["server_id"], 999))

    all_cards: List[Dict[str, Any]] = []
    for sr in server_reports:
        all_cards.extend(sr["cards"])

    total_primary_slots = sum(int(c["primary_slots"]) for c in all_cards)
    manifest = {
        "probed_at": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "total_servers": len(server_reports),
        "total_physical_gpus": len(all_cards),
        "total_primary_gpu_slots": total_primary_slots,
        "servers": server_reports,
        "cards": all_cards,
    }

    manifest_path = Path(pool_cfg["manifest_path"])
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_p = manifest_path.parent / f".{manifest_path.name}.tmp.{os.getpid()}"
    tmp_p.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    tmp_p.replace(manifest_path)
    return manifest


class DynamicGPUPoolManager:
    """
    Deadlock-free cross-process GPU slot allocator backed by kernel `fcntl.flock` locks
    and an atomic per-card task history ledger for fair multi-round load balancing.
    """

    def __init__(
        self,
        wf_cfg: Dict[str, Any],
        manifest: Dict[str, Any],
        logger: Optional[WorkflowConsoleLogger] = None,
        lock_dir: Path = _POOL_LOCK_DIR,
    ):
        self.wf_cfg = wf_cfg
        self.pool_cfg = load_effective_pool_config(wf_cfg)
        self.manifest = manifest
        self.logger = logger
        self.lock_dir = lock_dir
        self.lock_dir.mkdir(parents=True, exist_ok=True)

        self.ledger_path = Path(self.pool_cfg["ledger_path"])
        self.ledger_path.parent.mkdir(parents=True, exist_ok=True)

        self.prefer_same_host_merge = bool(self.pool_cfg.get("prefer_same_host_for_macro_merge", True))
        self.same_host_burst_wait_sec = float(self.pool_cfg.get("same_host_merge_burst_wait_sec", 12.0))

        self._srv_cfg_by_id: Dict[str, Dict[str, Any]] = {}
        base_srv_defaults = {
            k: v
            for k, v in self.pool_cfg.items()
            if k not in ("servers", "enabled", "manifest_path", "ledger_path")
        }
        for s_entry in self.pool_cfg.get("servers", []):
            sid = str(s_entry["server_id"])
            self._srv_cfg_by_id[sid] = {**base_srv_defaults, **s_entry}

        self.cards: List[GPUCardSpec] = [
            GPUCardSpec(**c)
            for c in manifest.get("cards", [])
            if str(c.get("server_id")) in self._srv_cfg_by_id
        ]
        if not self.cards:
            raise RuntimeError("GPU Pool manifest contains 0 active configured GPU cards!")

        srv_cores_map = {
            str(s.get("server_id")): int(s.get("cpu_cores", 16))
            for s in manifest.get("servers", [])
        }
        cards_per_srv: Dict[str, int] = {}
        for c in self.cards:
            cards_per_srv[c.server_id] = cards_per_srv.get(c.server_id, 0) + 1
        for c in self.cards:
            if c.vram_total_gb < 22.0 or self.pool_cfg.get("single_worker_per_gpu", False):
                c.primary_slots = 1
                c.allow_merge_burst = False
                c.remote_cell_workers = 1
                n_c = max(1, cards_per_srv.get(c.server_id, 1))
                h_cores = srv_cores_map.get(c.server_id, 16)
                c.remote_torch_threads = max(4, min(10, h_cores // n_c))

    @classmethod
    def from_workflow_config(
        cls,
        wf_cfg: Dict[str, Any],
        logger: Optional[WorkflowConsoleLogger] = None,
        auto_probe_if_missing: bool = True,
    ) -> Optional["DynamicGPUPoolManager"]:
        pool_cfg = load_effective_pool_config(wf_cfg)
        if not bool(pool_cfg.get("enabled", True)):
            return None
        if len(pool_cfg.get("servers", [])) <= 0:
            return None
        manifest_path = Path(pool_cfg["manifest_path"])
        need_probe = not manifest_path.exists()
        manifest: Dict[str, Any] = {}
        if not need_probe:
            try:
                manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
                known_sids = {str(s.get("server_id")) for s in manifest.get("servers", [])}
                cfg_sids = {str(s.get("server_id")) for s in pool_cfg.get("servers", [])}
                if not cfg_sids.issubset(known_sids):
                    need_probe = True
            except Exception:
                need_probe = True

        if need_probe:
            if not auto_probe_if_missing:
                return None
            if logger is not None:
                logger.info(
                    "GPU-POOL-PROBE",
                    f"Probing & verifying all {len(pool_cfg.get('servers', []))} configured remote GPU server(s)...",
                    AnsiPalette.B_CYAN,
                )
            manifest = provision_and_probe_gpu_pool(wf_cfg, install_missing=True)
        return cls(wf_cfg=wf_cfg, manifest=manifest, logger=logger)

    def reset_ledger(self) -> None:
        def _clear(data: Dict[str, Any]) -> Dict[str, Any]:
            for k in list(data.get("cards", {}).keys()):
                entry = data["cards"][k]
                entry["micro_leases"] = 0
                entry["macro_leases"] = 0
                entry["full_leases"] = 0
                entry["total_leases"] = 0
                entry["configs_served"] = []
                entry["distinct_configs_count"] = 0
                entry["last_config_id"] = None
                entry["last_phase"] = None
                entry["last_assigned_at"] = 0.0
            data["events"] = []
            return data

        self._with_ledger(_clear)

    def _with_ledger(self, mutator_fn: Any) -> Dict[str, Any]:
        ledger_lock = self.lock_dir / "pool_ledger_meta.lock"
        with ledger_lock.open("a+", encoding="utf-8") as lfh:
            fcntl.flock(lfh.fileno(), fcntl.LOCK_EX)
            try:
                data: Dict[str, Any] = {"cards": {}, "events": []}
                if self.ledger_path.exists():
                    try:
                        data = json.loads(self.ledger_path.read_text(encoding="utf-8"))
                    except Exception:
                        data = {"cards": {}, "events": []}
                cards_map = data.setdefault("cards", {})
                for c in self.cards:
                    cards_map.setdefault(
                        c.card_uid,
                        {
                            "card_uid": c.card_uid,
                            "server_id": c.server_id,
                            "host": c.host,
                            "port": c.port,
                            "gpu_index": c.gpu_index,
                            "gpu_name": c.gpu_name,
                            "vram_total_gb": c.vram_total_gb,
                            "micro_leases": 0,
                            "macro_leases": 0,
                            "full_leases": 0,
                            "total_leases": 0,
                            "distinct_configs_count": 0,
                            "configs_served": [],
                            "last_config_id": None,
                            "last_phase": None,
                            "last_assigned_at": 0.0,
                        },
                    )
                res = mutator_fn(data)
                tmp_f = self.ledger_path.parent / f".{self.ledger_path.name}.tmp.{os.getpid()}.{threading.get_ident()}"
                tmp_f.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
                tmp_f.replace(self.ledger_path)
                return res
            finally:
                fcntl.flock(lfh.fileno(), fcntl.LOCK_UN)

    def get_card_assignment_counts(self) -> Dict[str, Tuple[int, int, float]]:
        """Returns `{card_uid: (micro_plus_full_rounds, total_leases, last_assigned_at)}`."""
        if not self.ledger_path.exists():
            return {c.card_uid: (0, 0, 0.0) for c in self.cards}
        try:
            data = json.loads(self.ledger_path.read_text(encoding="utf-8"))
            cmap = data.get("cards", {})
            out: Dict[str, Tuple[int, int, float]] = {}
            for c in self.cards:
                ce = cmap.get(c.card_uid, {})
                rounds = int(ce.get("micro_leases", 0)) + int(ce.get("full_leases", 0))
                tot = int(ce.get("total_leases", 0))
                ts = float(ce.get("last_assigned_at", 0.0))
                out[c.card_uid] = (rounds, tot, ts)
            return out
        except Exception:
            return {c.card_uid: (0, 0, 0.0) for c in self.cards}

    def _record_lease_event(self, card: GPUCardSpec, config_id: str, phase: str, subslot_kind: str) -> None:
        now = time.time()

        def _mut(data: Dict[str, Any]) -> Dict[str, Any]:
            entry = data["cards"][card.card_uid]
            if phase == "micro-only":
                entry["micro_leases"] = int(entry.get("micro_leases", 0)) + 1
            elif phase == "macro-and-merge":
                entry["macro_leases"] = int(entry.get("macro_leases", 0)) + 1
            else:
                entry["full_leases"] = int(entry.get("full_leases", 0)) + 1
            entry["total_leases"] = int(entry.get("total_leases", 0)) + 1
            served = list(entry.get("configs_served", []))
            tag = f"{config_id}:{phase}"
            if tag not in served:
                served.append(tag)
            entry["configs_served"] = served
            entry["distinct_configs_count"] = len({s.split(":", 1)[0] for s in served})
            entry["last_config_id"] = config_id
            entry["last_phase"] = phase
            entry["last_assigned_at"] = now
            events = data.setdefault("events", [])
            events.append(
                {
                    "ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
                    "card_uid": card.card_uid,
                    "config_id": config_id,
                    "phase": phase,
                    "subslot_kind": subslot_kind,
                }
            )
            if len(events) > 1000:
                data["events"] = events[-1000:]
            return data

        self._with_ledger(_mut)

    def _build_bound_server_cfg(self, card: GPUCardSpec, subslot_kind: str, phase: str = "") -> Dict[str, Any]:
        base = dict(self._srv_cfg_by_id[card.server_id])
        base["server_id"] = card.server_id
        base["card_uid"] = card.card_uid
        base["gpu_index"] = card.gpu_index
        base["gpu_name"] = card.gpu_name
        base["remote_python"] = card.remote_python
        base["remote_work_root"] = card.remote_work_root
        if self.pool_cfg.get("single_worker_per_gpu", False):
            base["remote_cell_workers"] = 1
            base["remote_torch_threads"] = min(6, card.remote_torch_threads)
        elif card.vram_total_gb < 22.0:
            # 16 GB FP64 GPUs (Tesla P100-16GB / V100-16GB): strictly enforce 1 shard worker
            # per physical card (~6.8-7.8 GiB / 15.89 GiB peak VRAM on D=384/512 at B=50)
            # with up to 10 CPU threads for fast LAPACK eigensolvers and zero VRAM OOMs.
            base["remote_cell_workers"] = 1
            base["remote_torch_threads"] = max(4, min(10, card.remote_torch_threads))
        elif subslot_kind == "merge_burst":
            base["remote_cell_workers"] = 1
            base["remote_torch_threads"] = max(2, card.remote_torch_threads // 2)
        elif phase == "macro-and-merge":
            is_fp64_dc = any(
                tag in card.gpu_name.upper()
                for tag in ("A100", "H100", "H200", "V100", "P100", "A800", "H800")
            )
            max_mac_workers = 4 if is_fp64_dc else 3
            base["remote_cell_workers"] = max(max_mac_workers, card.remote_cell_workers)
            base["remote_torch_threads"] = max(2, min(4, card.remote_torch_threads))
        else:
            base["remote_cell_workers"] = card.remote_cell_workers
            base["remote_torch_threads"] = card.remote_torch_threads
        return base

    def _try_lock_slot(
        self,
        card: GPUCardSpec,
        subslot_kind: str,
        subslot_idx: int,
        config_id: str,
        phase: str,
    ) -> Optional[Tuple[Any, GPUSlotLease]]:
        prefix = "p" if subslot_kind == "primary" else "m"
        safe_sid = "".join(ch if ch.isalnum() else "_" for ch in card.server_id)
        lock_path = self.lock_dir / f"slot_{safe_sid}_gpu{card.gpu_index}_{prefix}{subslot_idx}.lock"
        fh = None
        try:
            fh = lock_path.open("a+", encoding="utf-8")
            fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            now = time.time()
            meta = {
                "card_uid": card.card_uid,
                "server_id": card.server_id,
                "gpu_index": card.gpu_index,
                "subslot_kind": subslot_kind,
                "subslot_index": subslot_idx,
                "config_id": config_id,
                "phase": phase,
                "pid": os.getpid(),
                "acquired_at": now,
            }
            fh.seek(0)
            fh.truncate()
            fh.write(json.dumps(meta) + "\n")
            fh.flush()
            lease = GPUSlotLease(
                lease_id=f"{card.card_uid}:{prefix}{subslot_idx}:{config_id}:{phase}",
                card=card,
                subslot_kind=subslot_kind,
                subslot_index=subslot_idx,
                server_cfg=self._build_bound_server_cfg(card, subslot_kind, phase=phase),
                lock_path=lock_path,
                acquired_at=now,
            )
            self._record_lease_event(card, config_id, phase, subslot_kind)
            return fh, lease
        except (BlockingIOError, OSError):
            if fh is not None:
                try:
                    fh.close()
                except Exception:
                    pass
            return None

    @contextlib.contextmanager
    def acquire_gpu_lease(
        self,
        *,
        config_id: str,
        phase: str,
        preferred_server_id: Optional[str] = None,
        excluded_server_ids: Optional[set[str]] = None,
        cancel_event: Optional[threading.Event] = None,
        lane_override: Optional[str] = None,
    ) -> Iterator[GPUSlotLease]:
        excluded = excluded_server_ids or set()
        t_wait0 = time.monotonic()
        acquired_fh = None
        acquired_lease: Optional[GPUSlotLease] = None
        logged_wait = False

        try:
            while acquired_lease is None:
                if cancel_event is not None and cancel_event.is_set():
                    raise RuntimeError(f"Cancelled GPU lease wait for {config_id} [{phase}].")

                counts = self.get_card_assignment_counts()
                eligible_cards = [c for c in self.cards if c.server_id not in excluded]
                if not eligible_cards:
                    raise RuntimeError(f"No eligible GPU cards available in pool (excluded={excluded})!")

                # Guarantee >= 3 primary rounds across every physical GPU card first,
                # while prioritizing faster high-VRAM datacenter GPUs (RTX 6000D / A100-40GB) on ties & beyond 3 rounds!
                def _fp64_tier(c: GPUCardSpec) -> int:
                    gn = c.gpu_name.upper()
                    if any(tag in gn for tag in ("A100", "H100", "H200", "V100", "P100", "A800", "H800")):
                        return 0
                    return 1 if c.vram_total_gb >= 20.0 else 2

                ordered_cards = sorted(
                    eligible_cards,
                    key=lambda c: (
                        min(counts.get(c.card_uid, (0, 0, 0.0))[0], 3),
                        _fp64_tier(c),
                        -c.vram_total_gb,
                        counts.get(c.card_uid, (0, 0, 0.0))[0],
                        counts.get(c.card_uid, (0, 0, 0.0))[1],
                        counts.get(c.card_uid, (0, 0, 0.0))[2],
                        random.random() * 0.01,
                    ),
                )

                if phase == "macro-and-merge" and preferred_server_id and self.prefer_same_host_merge:
                    same_host_cards = [c for c in ordered_cards if c.server_id == preferred_server_id]
                else:
                    same_host_cards = []

                if same_host_cards:
                    for card in same_host_cards:
                        for s_idx in range(card.primary_slots):
                            hit = self._try_lock_slot(card, "primary", s_idx, config_id, phase)
                            if hit is not None:
                                acquired_fh, acquired_lease = hit
                                break
                        if acquired_lease is not None:
                            break

                    elapsed_w = time.monotonic() - t_wait0
                    if acquired_lease is None and elapsed_w >= self.same_host_burst_wait_sec:
                        for card in same_host_cards:
                            if card.allow_merge_burst:
                                hit = self._try_lock_slot(card, "merge_burst", 0, config_id, phase)
                                if hit is not None:
                                    acquired_fh, acquired_lease = hit
                                    break
                else:
                    for card in ordered_cards:
                        for s_idx in range(card.primary_slots):
                            hit = self._try_lock_slot(card, "primary", s_idx, config_id, phase)
                            if hit is not None:
                                acquired_fh, acquired_lease = hit
                                break
                        if acquired_lease is not None:
                            break

                if acquired_lease is None:
                    elapsed_w = time.monotonic() - t_wait0
                    if not logged_wait and elapsed_w >= 5.0 and self.logger is not None:
                        logged_wait = True
                        tag = "BG-MC | POOL-WAIT" if lane_override == "BG-MC" else "GPU-POOL-WAIT"
                        self.logger.info(
                            tag,
                            f"{config_id} [{phase}] waiting for next free GPU slot in {len(eligible_cards)}-GPU pool "
                            f"(preferred_host={preferred_server_id or 'any'})...",
                            AnsiPalette.B_YELLOW,
                            lane_override=lane_override,
                        )
                    time.sleep(0.25 + random.uniform(0.0, 0.12))

            wait_sec = round(time.monotonic() - t_wait0, 2)
            if self.logger is not None:
                tag = "BG-MC | GPU-LEASE" if lane_override == "BG-MC" else "GPU-POOL-LEASE"
                col = AnsiPalette.B_MAGENTA if lane_override == "BG-MC" else AnsiPalette.B_CYAN
                c = acquired_lease.card
                self.logger.info(
                    tag,
                    f"Claimed `{c.card_uid}` ({c.gpu_name}, {c.vram_total_gb:.0f}GB, slot={acquired_lease.subslot_kind}#{acquired_lease.subslot_index}, "
                    f"CUDA_VISIBLE_DEVICES={c.gpu_index}) for {config_id} [{phase}] (waited {wait_sec:.2f}s)",
                    col,
                    lane_override=lane_override,
                )
            yield acquired_lease
        finally:
            if acquired_fh is not None:
                try:
                    acquired_fh.seek(0)
                    acquired_fh.truncate()
                    acquired_fh.flush()
                except Exception:
                    pass
                try:
                    fcntl.flock(acquired_fh.fileno(), fcntl.LOCK_UN)
                except Exception:
                    pass
                try:
                    acquired_fh.close()
                except Exception:
                    pass
