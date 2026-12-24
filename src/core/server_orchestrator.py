"""Upload a reviewed pair of solvers and retrieve one isolated, fresh GPU run."""
from __future__ import annotations

import base64
import hashlib
import shlex
import uuid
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


class InsufficientCapacity(RuntimeError):
    """The remote preflight stopped before executing either solver."""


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


def host_key_options(cfg):
    store = Path(cfg.get("cluster_state_dir") or ".cluster_state") / "known_hosts"
    if store.is_file():
        return ("StrictHostKeyChecking=yes", 'UserKnownHostsFile="' + str(store.resolve()) + '"')
    return ("StrictHostKeyChecking=accept-new", "UserKnownHostsFile=~/.ssh/known_hosts")


def _b64_py_exec_cmd(remote_python: str, py_source: str) -> str:
    b64 = base64.b64encode(py_source.encode("utf-8")).decode("ascii")
    return f"{remote_python} -c \"import base64; exec(base64.b64decode('{b64}'))\""


def _build_locked_runner_wrapper_script(
    lock_file: str,
    work_dir: str,
    remote_python: str,
    runner_argv: List[str],
    torch_threads: int,
    gpu_index: Optional[int] = None,
    min_vram_gib: int = 12,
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
        "for key in ('OPENAI_API_KEY','DEEPSEEK_API_KEY','DMFT_LLM_API_KEY','DMFT_SRV_TOKEN'):\n"
        "    env.pop(key, None)\n"
        + cuda_bind_line
        + f"env['DMFT_TORCH_THREADS'] = {str(torch_threads)!r}\n"
        f"for k in ('OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):\n"
        f"    env[k] = {str(torch_threads)!r}\n"
        "from pathlib import Path\n"
        "import hashlib, json\n"
        "review = json.loads((Path(work_dir) / 'review.json').read_text())\n"
        "for name, digest in review.items():\n"
        "    if hashlib.sha256((Path(work_dir) / name).read_bytes()).hexdigest() != digest:\n"
        "        raise ValueError('GPU input changed after approval: '+name)\n"
        "free = int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])*1024\n"
        "for limit, used in [('memory.max','memory.current'),('memory/memory.limit_in_bytes','memory/memory.usage_in_bytes')]:\n"
        "    root=Path('/sys/fs/cgroup')\n"
        "    if (root/limit).exists() and (root/limit).read_text().strip().isdigit():\n"
        "        free=min(free,int((root/limit).read_text())-int((root/used).read_text()))\n"
        "if free < 12*1024**3: raise RuntimeError('Low host memory, GPU dispatch deferred')\n"
        "gpu = env.get('CUDA_VISIBLE_DEVICES','0').split(',')[0]\n"
        "query=['nvidia-smi','-i',gpu,'--query-gpu=memory.free','--format=csv,noheader,nounits']\n"
        f"if int(subprocess.check_output(query).strip()) < {1024 * max(12, int(min_vram_gib))}: raise RuntimeError('Low VRAM, dispatch deferred')\n"
        "probe = 'import torch; torch.ones(2,2,dtype=torch.bool).all(dim=(-2,-1))'\n"
        "if subprocess.run([cmd[0], '-c', probe], env=env, stdout=sys.stderr).returncode:\n"
        "    raise RuntimeError('Incompatible Torch reductions, GPU dispatch deferred')\n"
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
        self.control_path = server_cfg.get("control_path")
        self.host_keys = host_key_options(server_cfg)
        self.password = resolve_server_password(server_cfg)
        self.remote_python = str(server_cfg["remote_python"])
        self.remote_work_root = str(server_cfg["remote_work_root"]).rstrip("/")
        self.connect_timeout = int(server_cfg.get("connect_timeout_sec", 25))
        self.keepalive_interval = int(server_cfg.get("keepalive_interval_sec", 10))
        self.keepalive_max = int(server_cfg.get("keepalive_count_max", 2880))
        self.execution_timeout = int(server_cfg.get("execution_timeout_sec", 28800))
        self.remote_cell_workers = max(1, int(server_cfg.get("remote_cell_workers", 1)))
        self.min_vram_gib = max(12, int(server_cfg.get("min_vram_gib", 12)))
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
                hk_opt, kh_opt = self.host_keys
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
                if self.control_path:
                    cmd.extend(["-S", self.control_path])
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
                if "Incompatible Torch reductions, GPU dispatch deferred" in stderr_log:
                    raise InsufficientCapacity(f"Unsupported Torch runtime for {config_id} on {self.card_uid}")
                if any(marker in stderr_log for marker in ("Low host memory, GPU dispatch deferred",
                                                          "Low VRAM, dispatch deferred")):
                    raise InsufficientCapacity(f"Insufficient memory for {config_id} on {self.card_uid}")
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

    def execute_remote_grid_and_fetch(
        self, *, config_id: str, local_compute_dir: Path, grid_dict: Dict[str, Any],
        runner_template_path: Path, approval: dict,
        cancel_event: Optional[threading.Event] = None,
    ) -> Dict[str, Any]:
        """Full runs have no shared cell cache and cannot reuse old remote results."""
        receipt = local_compute_dir.parent / "00_audit" / "execution_approval.json"
        if (receipt.parent / "hold").exists():
            raise ValueError("Upstream correction pending")
        if approval["config_id"] != config_id or json.loads(receipt.read_text()) != approval:
            raise ValueError("Missing or mismatched execution approval")
        mode = "full"
        local_compute_dir.mkdir(parents=True, exist_ok=True)
        results_dir = local_compute_dir / "results"

        grid_json_path = local_compute_dir / "deadly_triad_grid.json"
        grid_json_path.write_text(json.dumps(grid_dict, indent=2, ensure_ascii=False), encoding="utf-8")
        runner_dst = local_compute_dir / "remote_grid_runner.py"
        runner_dst.write_text(runner_template_path.read_text(encoding="utf-8"), encoding="utf-8")

        names = ["micro_mc_impl.py", "macro_dmft_impl.py", runner_dst.name, grid_json_path.name]
        hashes = {name: hashlib.sha256((local_compute_dir / name).read_bytes()).hexdigest() for name in names}
        if any(approval["sha256"][name] != digest for name, digest in hashes.items()):
            raise ValueError("Execution inputs changed since supervisor review")
        (local_compute_dir / "review.json").write_text(json.dumps(hashes, indent=2))
        remote_cfg_root = f"{self.remote_work_root}/{config_id}/{uuid.uuid4().hex}"
        remote_work_dir = f"{remote_cfg_root}/work_full"
        remote_results_dir = f"{remote_cfg_root}/results"
        remote_lock_path = f"{self.remote_work_root}/.gpu_{self.gpu_index or 0}.lock"
        runner_argv = [
            "--config-id", config_id, "--mode", mode, "--defer-plots",
            "--grid-json", f"{remote_work_dir}/deadly_triad_grid.json",
            "--out-dir", remote_results_dir, "--cell-workers", "1",
        ]
        wrapper_cmd = _b64_py_exec_cmd(
            self.remote_python,
            _build_locked_runner_wrapper_script(
                lock_file=remote_lock_path,
                work_dir=remote_work_dir,
                remote_python=self.remote_python,
                runner_argv=runner_argv,
                torch_threads=self.remote_torch_threads,
                gpu_index=self.gpu_index,
                min_vram_gib=self.min_vram_gib,
            ),
        )

        remote_cmd = (
            f"set -e; umask 077; mkdir -p {shlex.quote(remote_work_dir)} {shlex.quote(remote_results_dir)}; "
            f"tar -xzf - -C {shlex.quote(remote_work_dir)}; "
            f"{wrapper_cmd}; tar -czf - -C {shlex.quote(remote_results_dir)} ."
        )

        t_ssh0 = time.monotonic()
        staging_dir = self._run_batched_ssh_transfer(
            config_id=config_id,
            mode=mode,
            bundle_files=[
                (local_compute_dir / "micro_mc_impl.py", "micro_mc_impl.py"),
                (local_compute_dir / "macro_dmft_impl.py", "macro_dmft_impl.py"),
                (runner_dst, "remote_grid_runner.py"),
                (local_compute_dir / "review.json", "review.json"),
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
            incoming = staging_dir / "incoming"
            incoming.mkdir()
            with tarfile.open(download_tar, "r:gz") as tf_out:
                names_seen = set()
                for member in tf_out:
                    if member.isdir() and member.name in (".", "./"):
                        continue
                    if (not member.isfile() or Path(member.name).name != member.name.removeprefix("./")
                            or not Path(member.name).name.startswith(config_id + "_")):
                        raise ValueError("Unexpected GPU archive entry")
                    name = Path(member.name).name
                    if name in names_seen:
                        raise ValueError("Duplicate GPU result")
                    names_seen.add(name)
                for suffix in ("master_compute_summary.json", "grid_all_conditions_metrics.csv",
                               "macro_micro_averaged_curves.json.gz", "contrast_lines_index.json"):
                    if f"{config_id}_{suffix}" not in names_seen:
                        raise ValueError(f"Missing fresh GPU result {suffix}")
                tf_out.extractall(path=incoming, filter="data")
            summary_file = incoming / f"{config_id}_master_compute_summary.json"
            summary_data = json.loads(summary_file.read_text(encoding="utf-8"))
            for key, name in zip(("micro_code_sha256", "macro_code_sha256", "runner_sha256", "grid_sha256"), names):
                if summary_data.get(key) != hashes[name]:
                    raise ValueError(f"Remote result has mismatched {key}")
            summary_data["review_digest"] = approval["digest"]
            summary_data["executed_server_id"] = self.server_id
            summary_data["executed_card_uid"] = self.card_uid
            summary_data["executed_gpu_index"] = self.gpu_index
            summary_file.write_text(json.dumps(summary_data, indent=2, allow_nan=False))
            if results_dir.exists():
                archive = local_compute_dir.parent.parent / "superseded_results" / config_id / uuid.uuid4().hex
                archive.parent.mkdir(parents=True, exist_ok=True)
                results_dir.rename(archive)
            else:
                archive = None
            try:
                shutil.move(incoming, results_dir)
            except BaseException:
                if archive and not results_dir.exists():
                    archive.rename(results_dir)
                raise
            if self.logger is not None:
                self.logger.success(
                    "SSH-DOWNLOAD",
                    f"Unpacked remote GPU archive from `{self.card_uid}` ({dl_mb:.2f} MB, mode={mode}) in {time.monotonic() - t_ssh0:.2f}s -> {results_dir}",
                )
        finally:
            shutil.rmtree(staging_dir, ignore_errors=True)

        return summary_data
