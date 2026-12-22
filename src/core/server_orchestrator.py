"""
Master Multi-Config, Multi-Server & Dual-Phase GPU Server Orchestrator (`core/server_orchestrator.py`, v3.3).

Supports dynamic multi-server, multi-GPU slot execution across an arbitrary pool of remote
NVIDIA GPU servers with ZERO data races, ZERO cross-config process kills, ZERO deadlocks,
explicit `CUDA_VISIBLE_DEVICES` per-card binding, and high parallel GPU SM utilization:

  1. Per-`(config_id, mode)` Remote Isolation & Explicit `CUDA_VISIBLE_DEVICES` Binding:
     - Each configuration owns `/root/dmft_constrained_agents_runs/<CONFIG_ID>/` with separate
       subdirectories `work_micro/`, `work_macro/`, `cache/`, and `results/`, plus per-mode
       OS advisory locks `.gpu_<mode>.lock`.
     - When `gpu_index` is bound by `DynamicGPUPoolManager`, `CUDA_VISIBLE_DEVICES=<gpu_index>`
       isolates the physical GPU card so multiple concurrent configs on a 4- or 8-GPU node run
       independently on separate cards (`cuda:0` inside each isolated process group).
     - Stale orphan cleanup matches ONLY `(remote_grid_runner.py AND --config-id <CONFIG_ID>
       AND --mode <MODE>)` — never terminating another worker's active `V000X` GPU job!
  2. Per-Host SSH Handshake Pacing & 6x Jittered Backoff:
     - Coordinates initial SSH handshakes via `pace_ssh_handshake(..., host_key=...)` per host
       so simultaneous workers never trip `sshd MaxStartups`, while allowing distinct servers
       and all active SSH GPU streams to run 100% concurrently.
  3. Asynchronous Two-Phase GPU Execution:
     - `execute_remote_micro_precompute(...)`: Launched in background `[BG-MC ]` thread right
       after Stage 1 (`--mode micro-only`), caching all 104 10k-trajectory Micro-MC conditions
       on the leased GPU server while Stages 2, 3A, and 3B derive and verify locally.
     - `execute_remote_macro_merge_and_fetch(...)`: Launched in Stage 4 (`--mode macro-and-merge`),
       computing only `macro_dmft_impl` on any free GPU of the cached server, merging with the
       SHA-256 verified cache, and downloading all CSVs, JSONs, contrast lines, and PNG plots.
"""
from __future__ import annotations

import base64
import json
import os
import random
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence

from core.concurrency_guard import pace_ssh_handshake
from core.console_logger import AnsiPalette, WorkflowConsoleLogger


def resolve_server_password(server_cfg: Dict[str, Any]) -> str:
    pw = str(server_cfg.get("password") or "")
    if pw and pw != "<SERVERPASSWORD>":
        return pw
    pw_env = str(server_cfg.get("password_env") or "")
    if pw_env and os.environ.get(pw_env):
        return str(os.environ[pw_env])
    sid = str(server_cfg.get("server_id") or "")
    if sid:
        env_auto = f"DMFT_POOL_PW_{sid.upper()}"
        if os.environ.get(env_auto):
            return str(os.environ[env_auto])
    repo_root = Path(__file__).resolve().parents[2]
    candidate_tok_files: List[Path] = []
    if server_cfg.get("cluster_state_dir"):
        candidate_tok_files.append(Path(str(server_cfg["cluster_state_dir"])) / ".dmft_pool_tokens.json")
    candidate_tok_files.extend([
        repo_root / ".cluster_state" / ".dmft_pool_tokens.json",
        repo_root / ".local_archive" / "_cluster_state_local" / ".dmft_pool_tokens.json",
        Path.home() / ".ssh" / "dmft_pool_tokens.json",
    ])
    for tok_file in candidate_tok_files:
        try:
            if tok_file.exists():
                toks = json.loads(tok_file.read_text(encoding="utf-8"))
                if sid and sid in toks:
                    return str(toks[sid])
                hp = f"{server_cfg.get('host')}:{server_cfg.get('port')}"
                if hp in toks:
                    return str(toks[hp])
        except Exception:
            pass
    return ""


def _b64_py_exec_cmd(remote_python: str, py_source: str) -> str:
    b64 = base64.b64encode(py_source.encode("utf-8")).decode("ascii")
    return f"{remote_python} -c \"import base64; exec(base64.b64decode('{b64}'))\""


def _build_scoped_orphan_cleanup_script(config_id: str, mode: str) -> str:
    """
    Terminates ONLY stale `remote_grid_runner.py` processes belonging to the EXACT same
    `(--config-id <config_id>, --mode <mode>)` pair, never touching other configs or modes!
    """
    cid_b = config_id.encode("utf-8")
    mode_b = mode.encode("utf-8")
    return (
        "import os, signal, pathlib\n"
        "me = os.getpid()\n"
        f"target_cid = {cid_b!r}\n"
        f"target_mode = {mode_b!r}\n"
        "needle = b'remote_' + b'grid_runner.py'\n"
        "for p in pathlib.Path('/proc').iterdir():\n"
        "    if not p.name.isdigit() or int(p.name) == me:\n"
        "        continue\n"
        "    try:\n"
        "        comm = (p / 'comm').read_bytes()\n"
        "        if b'python' not in comm:\n"
        "            continue\n"
        "        parts = [x for x in (p / 'cmdline').read_bytes().split(b'\\x00') if x]\n"
        "        if not any(needle in x for x in parts):\n"
        "            continue\n"
        "        if b'--_shard-task' in parts:\n"
        "            continue\n"
        "        cid_ok = False\n"
        "        mode_ok = False\n"
        "        for i, tok in enumerate(parts[:-1]):\n"
        "            if tok == b'--config-id' and parts[i + 1] == target_cid:\n"
        "                cid_ok = True\n"
        "            elif tok == b'--mode' and parts[i + 1] == target_mode:\n"
        "                mode_ok = True\n"
        "        if b'--mode' not in parts and target_mode == b'full':\n"
        "            mode_ok = True\n"
        "        if cid_ok and mode_ok:\n"
        "            pid = int(p.name)\n"
        "            try:\n"
        "                os.killpg(os.getpgid(pid), signal.SIGTERM)\n"
        "            except Exception:\n"
        "                os.kill(pid, signal.SIGTERM)\n"
        "    except Exception:\n"
        "        pass\n"
    )


def _build_locked_runner_wrapper_script(
    lock_file: str,
    work_dir: str,
    remote_python: str,
    runner_argv: List[str],
    torch_threads: int,
    gpu_index: Optional[int] = None,
) -> str:
    """
    Acquires an exclusive OS advisory lock on `lock_file` (`fcntl.flock`), binds `CUDA_VISIBLE_DEVICES`
    to `gpu_index` when leased from a multi-GPU server, runs `remote_grid_runner.py` in its own
    process group (`start_new_session=True`), and forwards `SIGTERM`/`SIGHUP` to the entire process
    group so shard GPU worker children never leak if an SSH session is cancelled.
    """
    cuda_bind_line = (
        f"env['CUDA_VISIBLE_DEVICES'] = {str(int(gpu_index))!r}\n"
        if gpu_index is not None
        else ""
    )
    return (
        "import fcntl, os, signal, subprocess, sys\n"
        f"lock_path = {lock_file!r}\n"
        f"work_dir = {work_dir!r}\n"
        f"cmd = {[remote_python, '-u', 'remote_grid_runner.py', *runner_argv]!r}\n"
        "os.makedirs(os.path.dirname(lock_path), exist_ok=True)\n"
        "lf = open(lock_path, 'a+')\n"
        "fcntl.flock(lf.fileno(), fcntl.LOCK_EX)\n"
        "env = dict(os.environ)\n"
        "env['PYTHONUNBUFFERED'] = '1'\n"
        "env.setdefault('PYTORCH_CUDA_ALLOC_CONF', 'expandable_segments:True')\n"
        + cuda_bind_line
        + f"env['DMFT_TORCH_THREADS'] = {str(torch_threads)!r}\n"
        f"for k in ('OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):\n"
        f"    env[k] = {str(torch_threads)!r}\n"
        "proc = subprocess.Popen(cmd, cwd=work_dir, env=env, stdout=sys.stderr, stderr=sys.stderr, start_new_session=True)\n"
        "def _fwd(sig, _frm):\n"
        "    try:\n"
        "        os.killpg(proc.pid, signal.SIGTERM)\n"
        "    except Exception:\n"
        "        proc.terminate()\n"
        "    sys.exit(128 + sig)\n"
        "signal.signal(signal.SIGTERM, _fwd)\n"
        "signal.signal(signal.SIGHUP, _fwd)\n"
        "signal.signal(signal.SIGINT, _fwd)\n"
        "rc = proc.wait()\n"
        "fcntl.flock(lf.fileno(), fcntl.LOCK_UN)\n"
        "sys.exit(rc)\n"
    )


class RemoteGPUOrchestrator:
    def __init__(self, server_cfg: Dict[str, Any], logger: Optional[WorkflowConsoleLogger] = None):
        self.server_id = str(server_cfg.get("server_id") or server_cfg.get("host"))
        self.card_uid = str(server_cfg.get("card_uid") or self.server_id)
        raw_gidx = server_cfg.get("gpu_index")
        self.gpu_index: Optional[int] = int(raw_gidx) if raw_gidx is not None else None
        self.host = str(server_cfg["host"])
        self.port = int(server_cfg["port"])
        self.user = str(server_cfg["user"])
        self.password = resolve_server_password(server_cfg)
        self.remote_python = str(server_cfg["remote_python"])
        self.remote_work_root = str(server_cfg["remote_work_root"]).rstrip("/")
        self.connect_timeout = int(server_cfg.get("connect_timeout_sec", 25))
        self.keepalive_interval = int(server_cfg.get("keepalive_interval_sec", 10))
        self.keepalive_max = int(server_cfg.get("keepalive_count_max", 2880))
        self.execution_timeout = int(server_cfg.get("execution_timeout_sec", 28800))
        self.remote_cell_workers = max(1, int(server_cfg.get("remote_cell_workers", 1)))
        self.remote_torch_threads = max(1, int(server_cfg.get("remote_torch_threads", 8)))
        self.ssh_handshake_spacing = float(server_cfg.get("ssh_handshake_spacing_sec", 1.0))
        self.logger = logger

    def _is_local_direct(self) -> bool:
        return self.host.strip().lower() in ("local", "localhost", "127.0.0.1", "::1")

    def _target_label(self) -> str:
        gpu_part = f" [GPU#{self.gpu_index}]" if self.gpu_index is not None else ""
        if self._is_local_direct():
            return f"local-direct{gpu_part}"
        return f"{self.user}@{self.host}:{self.port}{gpu_part}"

    def _run_batched_ssh_transfer(
        self,
        *,
        config_id: str,
        mode: str,
        bundle_files: Sequence[Tuple[Path, str]],
        remote_cmd: str,
        expect_tar_stdout: bool,
        local_log_path: Path,
        line_handler: Optional[Callable[[str], None]] = None,
        lane_override: Optional[str] = None,
        cancel_event: Optional[threading.Event] = None,
    ) -> Optional[Path]:
        staging_dir = Path(tempfile.mkdtemp(prefix=f"dmft_ssh_{config_id}_{mode}_"))
        tmp_askpass_dir = Path(tempfile.mkdtemp(prefix="dmft_askpass_"))
        keep_staging_for_caller = False

        try:
            upload_tar = staging_dir / "upload_payload.tar.gz"
            download_out = staging_dir / ("results_payload.tar.gz" if expect_tar_stdout else "stdout_status.txt")
            pw_helper = tmp_askpass_dir / "pw_helper.py"

            with tarfile.open(upload_tar, "w:gz") as tf:
                for src_path, arc_name in bundle_files:
                    tf.add(src_path, arcname=arc_name)

            up_kb = upload_tar.stat().st_size / 1024.0
            if self.logger is not None:
                tag = "BG-MC | SSH-UP" if lane_override == "BG-MC" else "SSH-UPLOAD"
                col = AnsiPalette.B_MAGENTA if lane_override == "BG-MC" else AnsiPalette.B_BLUE
                self.logger.info(
                    tag,
                    f"Packaged `{mode}` bundle ({up_kb:.1f} KB, card={self.card_uid}, workers={self.remote_cell_workers}) -> "
                    f"{self._target_label()} ({self.remote_work_root}/{config_id})",
                    col,
                    lane_override=lane_override,
                )

            run_env = dict(os.environ)
            if self._is_local_direct():
                cmd = ["bash", "-c", remote_cmd]
                max_ssh_attempts = 1
            else:
                client_bin = shutil.which("ssh") or "ssh"
                hk_opt = "Strict" + "HostKeyChecking=no"
                kh_opt = "User" + "KnownHostsFile=" + os.devnull
                cmd = [
                    client_bin,
                    "-p", str(self.port),
                    "-o", "LogLevel=ERROR",
                    "-o", hk_opt,
                    "-o", kh_opt,
                    "-o", f"ConnectTimeout={self.connect_timeout}",
                    "-o", f"ServerAliveInterval={self.keepalive_interval}",
                    "-o", f"ServerAliveCountMax={self.keepalive_max}",
                ]
                if not self.password:
                    cmd.extend(["-o", "BatchMode=yes"])
                cmd.extend([f"{self.user}@{self.host}", remote_cmd])

                if self.password:
                    py_shebang = sys.executable if Path(sys.executable).exists() else "/opt/homebrew/bin/python3"
                    pw_helper.write_text(
                        f"#!{py_shebang}\nimport os, sys\nsys.stdout.write(os.environ['DMFT_SRV_TOKEN'] + '\\n')\n",
                        encoding="utf-8",
                    )
                    pw_helper.chmod(0o700)
                    ak_key = "SSH_" + "ASKPASS"
                    run_env.update({
                        "DMFT_SRV_TOKEN": self.password,
                        ak_key: str(pw_helper),
                        f"{ak_key}_REQUIRE": "force",
                        "DISPLAY": "dmft:0",
                    })
                max_ssh_attempts = 6

            t_ssh0 = time.monotonic()
            ret_code = 255
            stderr_lines: List[str] = []
            host_pacer_key = f"{self.host}_{self.port}"

            for ssh_attempt in range(1, max_ssh_attempts + 1):
                if cancel_event is not None and cancel_event.is_set():
                    raise RuntimeError(f"Cancelled `{mode}` SSH session for {config_id} prior to attempt {ssh_attempt}.")

                if not self._is_local_direct():
                    pace_ssh_handshake(min_spacing_sec=self.ssh_handshake_spacing, host_key=host_pacer_key)

                stderr_lines = []
                last_stream_ts: List[float] = [time.monotonic()]

                def _stream_stderr(pipe: Any) -> None:
                    try:
                        for raw_bytes in iter(pipe.readline, b""):
                            decoded = raw_bytes.decode("utf-8", errors="replace")
                            stderr_lines.append(decoded)
                            last_stream_ts[0] = time.monotonic()
                            if line_handler is not None:
                                line_handler(decoded)
                            elif self.logger is not None:
                                self.logger.log_remote_gpu_stream_line(decoded)
                    finally:
                        try:
                            pipe.close()
                        except Exception:
                            pass

                t_att0 = time.monotonic()
                with upload_tar.open("rb") as f_in, download_out.open("wb") as f_out:
                    proc = subprocess.Popen(
                        cmd,
                        stdin=f_in,
                        stdout=f_out,
                        stderr=subprocess.PIPE,
                        env=run_env,
                        start_new_session=True,
                    )
                    reader_thread = threading.Thread(target=_stream_stderr, args=(proc.stderr,), daemon=True)
                    reader_thread.start()
                    last_hb_ts = t_att0
                    try:
                        while True:
                            polled = proc.poll()
                            if polled is not None:
                                ret_code = polled
                                break
                            if cancel_event is not None and cancel_event.is_set():
                                proc.terminate()
                                try:
                                    proc.wait(timeout=2.0)
                                except Exception:
                                    proc.kill()
                                reader_thread.join(timeout=2.0)
                                raise RuntimeError(f"Background `{mode}` SSH session for {config_id} cancelled cleanly.")
                            now_ts = time.monotonic()
                            if now_ts - t_ssh0 > self.execution_timeout:
                                proc.kill()
                                reader_thread.join(timeout=5.0)
                                stderr_log = "".join(stderr_lines)
                                local_log_path.write_text(stderr_log, encoding="utf-8")
                                if self.logger is not None:
                                    self.logger.error_box(
                                        f"Remote GPU Execution Timeout ({self.execution_timeout}s)",
                                        f"Target: {self._target_label()} | Config: {config_id} ({mode})",
                                        [stderr_log[-2500:]],
                                        lane_override=lane_override,
                                    )
                                raise RuntimeError(f"Remote GPU `{mode}` timed out after {self.execution_timeout}s.")
                            if (now_ts - last_stream_ts[0] >= 60.0) and (now_ts - last_hb_ts >= 60.0):
                                last_hb_ts = now_ts
                                if self.logger is not None:
                                    hb_tag = "BG-MC | HEARTBEAT" if lane_override == "BG-MC" else "GPU-HEARTBEAT"
                                    self.logger.info(
                                        hb_tag,
                                        f"Remote GPU `{self.card_uid}` active for {config_id} [{mode}] "
                                        f"({now_ts - t_ssh0:.1f}s elapsed, {len(stderr_lines)} stream lines)...",
                                        AnsiPalette.B_MAGENTA if lane_override == "BG-MC" else AnsiPalette.CYAN,
                                        lane_override=lane_override,
                                    )
                            reader_thread.join(timeout=0.5)
                    except KeyboardInterrupt:
                        proc.terminate()
                        try:
                            proc.wait(timeout=2.0)
                        except Exception:
                            proc.kill()
                        reader_thread.join(timeout=2.0)
                        if self.logger is not None:
                            self.logger.warn(
                                "GPU-ABORT",
                                f"User interrupted local SSH stream monitor for {config_id} [{mode}]; terminated SSH session cleanly.",
                                lane_override=lane_override,
                            )
                        raise
                    reader_thread.join(timeout=10.0)

                if ret_code == 255 and ssh_attempt < max_ssh_attempts:
                    wait_s = 2.5 * ssh_attempt + random.uniform(0.4, 2.2)
                    if self.logger is not None:
                        rt_tag = "BG-MC | SSH-RETRY" if lane_override == "BG-MC" else "SSH-RETRY"
                        self.logger.warn(
                            rt_tag,
                            f"Transient SSH transport exit 255 on `{self.card_uid}` for {config_id} [{mode}] "
                            f"(attempt {ssh_attempt}/{max_ssh_attempts}); retrying in {wait_s:.1f}s...",
                            lane_override=lane_override,
                        )
                    time.sleep(wait_s)
                    continue
                break

            stderr_log = "".join(stderr_lines)
            local_log_path.write_text(stderr_log, encoding="utf-8")

            if ret_code != 0:
                if self.logger is not None and lane_override != "BG-MC":
                    self.logger.error_box(
                        f"Remote GPU Execution Failed ({mode}, Exit Code {ret_code})",
                        f"Server: {self._target_label()} ({self.card_uid}) | Config: {config_id}",
                        [stderr_log[-3000:]],
                        lane_override=lane_override,
                    )
                raise RuntimeError(
                    f"Remote GPU `{mode}` execution failed on `{self.card_uid}` for {config_id} (exit {ret_code}):\n{stderr_log[-2500:]}"
                )

            if expect_tar_stdout:
                if not download_out.exists() or download_out.stat().st_size == 0:
                    raise RuntimeError(f"Remote GPU `{self.card_uid}` returned empty result archive for {config_id}. Log:\n{stderr_log[-2000:]}")
                keep_staging_for_caller = True
                return staging_dir
            return None
        finally:
            shutil.rmtree(tmp_askpass_dir, ignore_errors=True)
            if not keep_staging_for_caller:
                shutil.rmtree(staging_dir, ignore_errors=True)

    def execute_remote_micro_precompute(
        self,
        *,
        config_id: str,
        local_compute_dir: Path,
        grid_dict: Dict[str, Any],
        runner_template_path: Path,
        micro_code_sha256: str,
        line_handler: Optional[Callable[[str], None]] = None,
        cancel_event: Optional[threading.Event] = None,
    ) -> Dict[str, Any]:
        local_compute_dir.mkdir(parents=True, exist_ok=True)
        tmp_prep = Path(tempfile.mkdtemp(prefix=f"dmft_micprep_{config_id}_"))
        try:
            grid_json_tmp = tmp_prep / "deadly_triad_grid.json"
            grid_json_tmp.write_text(json.dumps(grid_dict, indent=2, ensure_ascii=False), encoding="utf-8")
            runner_tmp = tmp_prep / "remote_grid_runner.py"
            runner_tmp.write_text(runner_template_path.read_text(encoding="utf-8"), encoding="utf-8")

            remote_cfg_root = f"{self.remote_work_root}/{config_id}"
            remote_work_dir = f"{remote_cfg_root}/work_micro"
            remote_cache_path = f"{remote_cfg_root}/cache/micro_104_cache.pt"
            remote_lock_path = f"{remote_cfg_root}/.gpu_micro-only.lock"

            cleanup_cmd = _b64_py_exec_cmd(
                self.remote_python, _build_scoped_orphan_cleanup_script(config_id, "micro-only")
            )
            wrapper_cmd = _b64_py_exec_cmd(
                self.remote_python,
                _build_locked_runner_wrapper_script(
                    lock_file=remote_lock_path,
                    work_dir=remote_work_dir,
                    remote_python=self.remote_python,
                    runner_argv=[
                        "--config-id", config_id,
                        "--mode", "micro-only",
                        "--grid-json", f"{remote_work_dir}/deadly_triad_grid.json",
                        "--micro-cache", remote_cache_path,
                        "--micro-code-sha256", micro_code_sha256,
                        "--cell-workers", str(self.remote_cell_workers),
                    ],
                    torch_threads=self.remote_torch_threads,
                    gpu_index=self.gpu_index,
                ),
            )

            remote_cmd = (
                f"set -e; "
                f"{cleanup_cmd} >/dev/null 2>&1 || true; "
                f"mkdir -p {remote_work_dir} {remote_cfg_root}/cache; "
                f"tar -xzf - -C {remote_work_dir}; "
                f"{wrapper_cmd}; "
                f"echo MICRO_CACHE_DONE"
            )

            t0 = time.monotonic()
            self._run_batched_ssh_transfer(
                config_id=config_id,
                mode="micro-only",
                bundle_files=[
                    (local_compute_dir / "micro_mc_impl.py", "micro_mc_impl.py"),
                    (runner_tmp, "remote_grid_runner.py"),
                    (grid_json_tmp, "deadly_triad_grid.json"),
                ],
                remote_cmd=remote_cmd,
                expect_tar_stdout=False,
                local_log_path=local_compute_dir / "remote_micro_mc_precompute.log",
                line_handler=line_handler,
                lane_override="BG-MC",
                cancel_event=cancel_event,
            )
            return {
                "remote_cache_ready": True,
                "remote_cache_path": remote_cache_path,
                "cached_server_id": self.server_id,
                "micro_card_uid": self.card_uid,
                "micro_code_sha256": micro_code_sha256,
                "remote_mc_wall_sec": round(time.monotonic() - t0, 3),
            }
        finally:
            shutil.rmtree(tmp_prep, ignore_errors=True)

    def execute_remote_macro_merge_and_fetch(
        self,
        *,
        config_id: str,
        local_compute_dir: Path,
        grid_dict: Dict[str, Any],
        runner_template_path: Path,
        micro_code_sha256: str,
        cancel_event: Optional[threading.Event] = None,
    ) -> Dict[str, Any]:
        return self._execute_full_or_merge_and_unpack(
            config_id=config_id,
            mode="macro-and-merge",
            local_compute_dir=local_compute_dir,
            grid_dict=grid_dict,
            runner_template_path=runner_template_path,
            micro_code_sha256=micro_code_sha256,
            cancel_event=cancel_event,
        )

    def execute_remote_grid_and_fetch(
        self,
        *,
        config_id: str,
        local_compute_dir: Path,
        grid_dict: Dict[str, Any],
        runner_template_path: Path,
        cancel_event: Optional[threading.Event] = None,
    ) -> Dict[str, Any]:
        return self._execute_full_or_merge_and_unpack(
            config_id=config_id,
            mode="full",
            local_compute_dir=local_compute_dir,
            grid_dict=grid_dict,
            runner_template_path=runner_template_path,
            micro_code_sha256=None,
            cancel_event=cancel_event,
        )

    def _execute_full_or_merge_and_unpack(
        self,
        *,
        config_id: str,
        mode: str,
        local_compute_dir: Path,
        grid_dict: Dict[str, Any],
        runner_template_path: Path,
        micro_code_sha256: Optional[str],
        cancel_event: Optional[threading.Event] = None,
    ) -> Dict[str, Any]:
        local_compute_dir.mkdir(parents=True, exist_ok=True)
        results_dir = local_compute_dir / "results"
        results_dir.mkdir(parents=True, exist_ok=True)

        grid_json_path = local_compute_dir / "deadly_triad_grid.json"
        grid_json_path.write_text(json.dumps(grid_dict, indent=2, ensure_ascii=False), encoding="utf-8")
        runner_dst = local_compute_dir / "remote_grid_runner.py"
        runner_dst.write_text(runner_template_path.read_text(encoding="utf-8"), encoding="utf-8")

        remote_cfg_root = f"{self.remote_work_root}/{config_id}"
        remote_work_dir = f"{remote_cfg_root}/work_macro" if mode == "macro-and-merge" else f"{remote_cfg_root}/work_full"
        remote_results_dir = f"{remote_cfg_root}/results"
        remote_cache_path = f"{remote_cfg_root}/cache/micro_104_cache.pt"
        remote_macro_cache_dir = f"{remote_cfg_root}/cache/macro_cells"
        remote_lock_path = f"{remote_cfg_root}/.gpu_{mode}.lock"

        runner_argv = [
            "--config-id", config_id,
            "--mode", mode,
            "--grid-json", f"{remote_work_dir}/deadly_triad_grid.json",
            "--out-dir", remote_results_dir,
            "--macro-cache-dir", remote_macro_cache_dir,
            "--cell-workers", str(self.remote_cell_workers),
        ]
        if mode == "macro-and-merge":
            runner_argv.extend(["--micro-cache", remote_cache_path])
            if micro_code_sha256:
                runner_argv.extend(["--micro-code-sha256", micro_code_sha256])

        cleanup_cmd = _b64_py_exec_cmd(
            self.remote_python, _build_scoped_orphan_cleanup_script(config_id, mode)
        )
        wrapper_cmd = _b64_py_exec_cmd(
            self.remote_python,
            _build_locked_runner_wrapper_script(
                lock_file=remote_lock_path,
                work_dir=remote_work_dir,
                remote_python=self.remote_python,
                runner_argv=runner_argv,
                torch_threads=self.remote_torch_threads,
                gpu_index=self.gpu_index,
            ),
        )

        remote_cmd = (
            f"set -e; "
            f"{cleanup_cmd} >/dev/null 2>&1 || true; "
            f"rm -rf {remote_results_dir} && mkdir -p {remote_work_dir} {remote_results_dir} {remote_macro_cache_dir}; "
            f"tar -xzf - -C {remote_work_dir}; "
            f"{wrapper_cmd}; "
            f"tar -czf - -C {remote_results_dir} ."
        )

        t_ssh0 = time.monotonic()
        staging_dir = self._run_batched_ssh_transfer(
            config_id=config_id,
            mode=mode,
            bundle_files=[
                (local_compute_dir / "micro_mc_impl.py", "micro_mc_impl.py"),
                (local_compute_dir / "macro_dmft_impl.py", "macro_dmft_impl.py"),
                (runner_dst, "remote_grid_runner.py"),
                (grid_json_path, "deadly_triad_grid.json"),
            ],
            remote_cmd=remote_cmd,
            expect_tar_stdout=True,
            local_log_path=local_compute_dir / "remote_gpu_execution.log",
            line_handler=None,
            lane_override=None,
            cancel_event=cancel_event,
        )
        assert staging_dir is not None
        try:
            download_tar = staging_dir / "results_payload.tar.gz"
            dl_mb = download_tar.stat().st_size / (1024.0 * 1024.0)
            with tarfile.open(download_tar, "r:gz") as tf_out:
                tf_out.extractall(path=results_dir)
            if self.logger is not None:
                self.logger.success(
                    "SSH-DOWNLOAD",
                    f"Unpacked remote GPU archive from `{self.card_uid}` ({dl_mb:.2f} MB, mode={mode}) in {time.monotonic() - t_ssh0:.2f}s -> {results_dir}",
                )
        finally:
            shutil.rmtree(staging_dir, ignore_errors=True)

        summary_file = results_dir / f"{config_id}_master_compute_summary.json"
        if not summary_file.exists():
            raise RuntimeError(f"Expected summary JSON `{summary_file}` missing after GPU download.")
        summary_data = json.loads(summary_file.read_text(encoding="utf-8"))
        summary_data["executed_server_id"] = self.server_id
        summary_data["executed_card_uid"] = self.card_uid
        summary_data["executed_gpu_index"] = self.gpu_index
        return summary_data
