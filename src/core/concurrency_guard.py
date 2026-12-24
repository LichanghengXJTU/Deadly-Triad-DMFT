"""
Deadlock-Free Cross-Process Concurrency Guards (`core/concurrency_guard.py`).

Enables 5+ simultaneous `./bin/dmft-derive Vxxxx` terminal processes on a single
workstation + single shared remote GPU server without deadlocks, data races, CPU thrashing,
or SSH `MaxStartups` handshake drops:

  1. `local_cpu_slot(...)`: Non-nested OS advisory file-lock pool (`/tmp/dmft_local_cpu_slot_XX.lock`
     via `fcntl.flock`) bounding concurrent heavy local compiler/PyTorch subprocesses (`lean`,
     `coqc`, `coqchk`, FP64 smoke & Pre-SSH consistency gates) across all open terminals.
     Locks are kernel-managed (auto-released even on `SIGKILL`) and NEVER nested with other locks,
     making deadlocks mathematically impossible.
  2. `pace_ssh_handshake(...)`: Short-lived OS advisory lock (`/tmp/dmft_ssh_handshake_pacer.lock`)
     that spaces simultaneous SSH TCP/auth handshakes by `min_spacing_sec` + random jitter so
     5-10+ concurrent terminals never trip `sshd MaxStartups` or SSH gateway proxy rate limits.
     Released immediately BEFORE the long-running GPU command executes so all remote GPU runs
     execute 100% in parallel.
  3. `build_bounded_thread_env(...)`: Caps OpenMP / MKL / Accelerate / PyTorch intra-process CPU
     threads so parallel local or remote worker processes never thrash spin-wait barriers.
"""
from __future__ import annotations

import contextlib
import fcntl
import os
import random
import sys
import time
from pathlib import Path
from typing import Dict, Iterator, Optional


_DEFAULT_SLOT_DIR = Path("/tmp/dmft_workflow_locks")


def compiler_slot():
    """Keep kernel checks moving while memory-intensive CPU tests occupy the pool."""
    # The first twelve locks are shared. On larger hosts, reserve some of
    # the remaining cores for Lean and Coq without admitting more Torch jobs.
    return local_cpu_slot(num_slots=min(18, max(12, (os.cpu_count() or 1) - 10)))


def _validation_capacity():
    """Share the existing locks. Large CPU controllers can opt into extra FP64 jobs."""
    requested = int(os.environ.get("DMFT_PREFLIGHT_SLOTS", "6"))
    slots = min(requested, 18, max(1, (os.cpu_count() or 1) // 2))
    # A four-sector Markov smoke test can use more than 10 GiB. Leave
    # room for the compiler, CUDA transfers and other processes on the host.
    if slots > 1:
        try:
            ram = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
            for filename in ("memory.max", "memory/memory.limit_in_bytes"):
                limit = Path("/sys/fs/cgroup") / filename
                if limit.exists() and (value := limit.read_text().strip()).isdigit():
                    ram = min(ram, int(value))
            slots = min(slots, int(ram // (20 * 1024**3)))
        except (ValueError, OSError, AttributeError):
            slots = min(2, slots)
    return max(1, slots)


def validation_slot():
    return local_cpu_slot(num_slots=_validation_capacity())


def validation_threads(markov: bool):
    """Allow opt-in parallelism only for dense Markov validations within the host budget."""
    if not markov:
        return 1
    default = "4" if sys.platform == "darwin" else "1"
    threads = int(os.environ.get("DMFT_MARKOV_THREADS", default))
    return max(1, min(threads, 4, (os.cpu_count() or 1) // _validation_capacity()))


def build_bounded_thread_env(
    base_env: Optional[Dict[str, str]] = None,
    num_threads: int = 4,
) -> Dict[str, str]:
    env = dict(base_env if base_env is not None else os.environ)
    for name in ("OPENAI_API_KEY", "DMFT_LLM_API_KEY", "DEEPSEEK_API_KEY", "DMFT_SSH_PASSWORD"):
        env.pop(name, None)
    nt = str(max(1, int(num_threads)))
    env["OMP_NUM_THREADS"] = nt
    env["MKL_NUM_THREADS"] = nt
    env["OPENBLAS_NUM_THREADS"] = nt
    env["VECLIB_MAXIMUM_THREADS"] = nt
    env["NUMEXPR_NUM_THREADS"] = nt
    env["DMFT_TORCH_THREADS"] = nt
    return env


@contextlib.contextmanager
def local_cpu_slot(
    num_slots: int = 12,
    poll_interval_sec: float = 0.08,
    lock_dir: Path = _DEFAULT_SLOT_DIR,
) -> Iterator[int]:
    """
    Acquires one of `0 .. num_slots-1` cross-process execution slots using non-blocking
    `fcntl.flock`. Automatically released by OS kernel on process exit/crash.
    Never acquire another lock inside this context beyond running an isolated leaf subprocess.
    """
    n_slots = max(1, int(num_slots))
    try:
        lock_dir.mkdir(parents=True, exist_ok=True)
    except OSError:
        yield -1
        return

    start_offset = (os.getpid() + random.randint(0, n_slots - 1)) % n_slots
    acquired_fh = None
    acquired_idx = -1
    try:
        while acquired_fh is None:
            for offset in range(n_slots):
                idx = (start_offset + offset) % n_slots
                slot_path = lock_dir / f"cpu_slot_{idx:02d}.lock"
                fh = None
                try:
                    fh = slot_path.open("a+", encoding="utf-8")
                    fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                    acquired_fh = fh
                    acquired_idx = idx
                    break
                except (BlockingIOError, OSError):
                    if fh is not None:
                        try:
                            fh.close()
                        except Exception:
                            pass
            if acquired_fh is None:
                time.sleep(poll_interval_sec + random.uniform(0.0, 0.04))
        yield acquired_idx
    finally:
        if acquired_fh is not None:
            try:
                fcntl.flock(acquired_fh.fileno(), fcntl.LOCK_UN)
            except Exception:
                pass
            try:
                acquired_fh.close()
            except Exception:
                pass


def pace_ssh_handshake(
    min_spacing_sec: float = 1.25,
    lock_dir: Path = _DEFAULT_SLOT_DIR,
    host_key: Optional[str] = None,
) -> None:
    """
    Serializes ONLY the ~1.0-1.25s spacing window prior to launching an `ssh` handshake against
    the same remote `sshd` endpoint, preventing simultaneous unauthenticated connection bursts
    against `sshd MaxStartups` while allowing handshakes to distinct servers concurrently.
    Releases the file lock immediately on return.
    """
    try:
        lock_dir.mkdir(parents=True, exist_ok=True)
        safe_key = "".join(ch if ch.isalnum() else "_" for ch in (host_key or "global"))
        pacer_path = lock_dir / f"ssh_handshake_pacer_{safe_key}.lock"
        with pacer_path.open("a+", encoding="utf-8") as fh:
            fcntl.flock(fh.fileno(), fcntl.LOCK_EX)
            try:
                fh.seek(0)
                raw = fh.read().strip()
                last_ts = float(raw) if raw else 0.0
            except ValueError:
                last_ts = 0.0

            now = time.time()
            target_ts = last_ts + float(min_spacing_sec) + random.uniform(0.05, 0.25)
            if target_ts > now:
                wait_s = min(target_ts - now, 5.0)
                time.sleep(wait_s)
                now = time.time()

            fh.seek(0)
            fh.truncate()
            fh.write(f"{now:.6f}\n")
            fh.flush()
            fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
    except OSError:
        time.sleep(random.uniform(0.1, 0.5))
