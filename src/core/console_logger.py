"""
Rich ANSI Colorful, Dual-Lane & Atomic-Block Thread-Safe Console Logger (`core/console_logger.py`).

Provides detailed, ~250-line end-to-end observability across all 6 stages of the
Constrained Multi-Agent DMFT Derivation, Dual Formal Verification (Lean 4 & Coq 8.20),
Post-Stage-1 Asynchronous Microscopic Monte Carlo Precomputation, and Stage-4 Macro DMFT
+ Merge GPU Matrix-Grid Workflow:
  - Atomic multi-line block locking (`threading.RLock`) so concurrent Background Micro-MC
    events (`[BG-MC ]`) and Main-Thread Derivation/Formal-Proof events (`[DERIVE]`) NEVER
    split banners, gatekeeper rejection diagnostics, or stage digests mid-block
  - Thread-local lane badges (`[DERIVE]` vs `[BG-MC ]`) via `lane_context("BG-MC")`
  - Quiet, high-signal per-suite milestone tracking for background 104-condition Micro-MC
    during Stages 2-3 (with 100% of raw per-cell MC lines archived to
    `04_compute_and_curves/async_micro_mc_stream.log`)
  - Stage-4 `[ASYNC MICRO-MC CACHE DIGEST]` card + un-interleaved 104-condition Macro+Merge stream
  - Simultaneous plain-text archival tee to `00_audit/workflow_console.log`
"""
from __future__ import annotations

import contextlib
import datetime as _dt
import os
import re
import sys
import threading
import time
from pathlib import Path
from typing import Any, Dict, Iterable, Iterator, List, Optional, Sequence, Tuple, Union


_ANSI_ESCAPE_RE = re.compile(r"\x1b\[[0-9;]*m")
_CELL_PROGRESS_RE = re.compile(r"^\[(?P<idx>\d+)/(?P<tot>\d+)\]\s+(?P<cell_id>\S+)")
_SUITE_HEADER_RE = re.compile(r"^---\s*\[Suite\s+(?P<suite_id>[^:\]]+):\s*(?P<suite_title>[^\]]+)\]\s*---")
_REPO_ROOT_STR = str(Path(__file__).resolve().parents[2])
_SSH_HOST_REDACT_RE = re.compile(r"\b[\w.-]+@(?:[\w.-]+\.[A-Za-z]{2,}|(?:\d{1,3}\.){3}\d{1,3})(?::\d+)?")
_CLOUD_DOMAIN_REDACT_RE = re.compile(
    r"\b(?:[\w-]+\.)*(?:matpool|seetacloud|autodl|gpuhub|featurize)\.(?:com|pro|cn|net)(?::\d+)?\b",
    re.IGNORECASE,
)
_PUBLIC_IPV4_PORT_REDACT_RE = re.compile(r"\b(?!127\.0\.0\.1\b)(?!0\.0\.0\.0\b)(?:\d{1,3}\.){3}\d{1,3}(?::\d{2,5})\b")
_USER_HOME_REDACT_RE = re.compile(r"/(?:Users|home)/[\w.-]+/")
_ROOT_WORK_REDACT_RE = re.compile(r"/root/[\w.-]+/")
_API_KEY_REDACT_RE = re.compile(r"sk-[A-Za-z0-9_-]{16,}")


def sanitize_public_log_text(text: str) -> str:
    if not text:
        return text
    out = text.replace(_REPO_ROOT_STR + "/", "").replace(_REPO_ROOT_STR, ".")
    out = _SSH_HOST_REDACT_RE.sub("<REMOTE_GPU_HOST>", out)
    out = _CLOUD_DOMAIN_REDACT_RE.sub("<REMOTE_GPU_HOST>", out)
    out = _PUBLIC_IPV4_PORT_REDACT_RE.sub("<REMOTE_GPU_HOST>", out)
    out = _USER_HOME_REDACT_RE.sub("<USER_HOME>/", out)
    out = _ROOT_WORK_REDACT_RE.sub("<REMOTE_WORK_ROOT>/", out)
    out = _API_KEY_REDACT_RE.sub("<REDACTED_KEY>", out)
    return out


class AnsiPalette:
    RESET = "\033[0m"
    BOLD = "\033[1m"
    DIM = "\033[2m"

    RED = "\033[31m"
    GREEN = "\033[32m"
    YELLOW = "\033[33m"
    BLUE = "\033[34m"
    MAGENTA = "\033[35m"
    CYAN = "\033[36m"
    WHITE = "\033[37m"

    B_RED = "\033[91m"
    B_GREEN = "\033[92m"
    B_YELLOW = "\033[93m"
    B_BLUE = "\033[94m"
    B_MAGENTA = "\033[95m"
    B_CYAN = "\033[96m"
    B_WHITE = "\033[97m"

    BG_RED = "\033[41m"
    BG_GREEN = "\033[42m"
    BG_YELLOW = "\033[43m"
    BG_BLUE = "\033[44m"
    BG_MAGENTA = "\033[45m"
    BG_CYAN = "\033[46m"


def strip_ansi(text: str) -> str:
    return _ANSI_ESCAPE_RE.sub("", text)


def compact_preview(text: str, max_len: int = 96) -> str:
    one_line = " ".join(str(text).replace("\r", " ").replace("\n", " ").split())
    if len(one_line) <= max_len:
        return one_line
    return one_line[: max_len - 3] + "..."


class BackgroundMicroMCStreamTracker:
    """
    Stateful per-run tracker for background `--mode micro-only` GPU output.
    Tees 100% of raw GPU lines to `async_micro_mc_stream.log` while emitting concise,
    non-chaotic suite-completion milestones on the main console during Stages 2-3.
    """

    def __init__(self, logger: "WorkflowConsoleLogger", config_id: str, stream_log_path: Path):
        self.logger = logger
        self.config_id = config_id
        self.stream_log_path = stream_log_path
        self.stream_log_path.parent.mkdir(parents=True, exist_ok=True)
        if self.stream_log_path.exists():
            try:
                self.stream_log_path.unlink()
            except OSError:
                pass
        self._lock = threading.Lock()
        self.current_suite_id: Optional[str] = None
        self.current_suite_title: str = ""
        self.current_suite_cells: int = 0
        self.completed_cells: int = 0
        self.total_cells: int = 0
        self.last_cell_id: str = ""
        self.t0 = time.monotonic()

    def _append_archive(self, raw_line: str) -> None:
        ts = _dt.datetime.now().strftime("%H:%M:%S.%f")[:-3]
        try:
            with self.stream_log_path.open("a", encoding="utf-8") as fh:
                fh.write(f"[{ts}] {sanitize_public_log_text(raw_line.rstrip())}\n")
        except OSError:
            pass

    def handle_line(self, raw_line: str) -> None:
        line = raw_line.rstrip("\r\n")
        if not line.strip():
            return
        s = line.strip()
        self._append_archive(s)
        P = AnsiPalette

        with self._lock:
            if s.startswith("Device:"):
                self.logger.info(
                    "BG-MC | GPU-HW",
                    f"{s} (full per-cell log -> {self.stream_log_path.name})",
                    P.B_MAGENTA,
                    lane_override="BG-MC",
                )
                return

            if "MICRO-ONLY CACHE READY" in s or "MICRO-ONLY CACHE REUSED" in s:
                self.logger.success(
                    "BG-MC | CACHE-READY",
                    s.strip("= "),
                    lane_override="BG-MC",
                )
                return

            if s.startswith("[WARN") or "Warning" in s or "Traceback" in s or "Error" in s:
                self.logger.warn(
                    "BG-MC | GPU-ALERT",
                    s,
                    lane_override="BG-MC",
                )
                return

            m_suite = _SUITE_HEADER_RE.match(s)
            if m_suite:
                new_sid = m_suite.group("suite_id").strip()
                new_title = m_suite.group("suite_title").strip()
                if self.current_suite_id is not None and self.current_suite_cells > 0:
                    pct = (100.0 * self.completed_cells / max(self.total_cells, 1)) if self.total_cells else 0.0
                    self.logger.info(
                        "BG-MC | SUITE-DONE",
                        f"{self.completed_cells:03d}/{self.total_cells:03d} ({pct:5.1f}%) | "
                        f"Finished {self.current_suite_id} ({self.current_suite_cells} cells, last={self.last_cell_id}) "
                        f"-> starting {new_sid} ({time.monotonic() - self.t0:.1f}s elapsed)",
                        P.B_MAGENTA,
                        lane_override="BG-MC",
                    )
                self.current_suite_id = new_sid
                self.current_suite_title = new_title
                self.current_suite_cells = 0
                return

            m_cell = _CELL_PROGRESS_RE.match(s)
            if m_cell:
                idx = int(m_cell.group("idx"))
                tot = int(m_cell.group("tot"))
                cid = m_cell.group("cell_id")
                self.completed_cells = idx
                self.total_cells = tot
                self.current_suite_cells += 1
                self.last_cell_id = cid

                if idx == 1 or idx == tot:
                    pct = 100.0 * idx / max(tot, 1)
                    suite_note = f" | Suite {self.current_suite_id} ({self.current_suite_cells} cells)" if self.current_suite_id else ""
                    self.logger.info(
                        "BG-MC | PROGRESS",
                        f"{idx:03d}/{tot:03d} ({pct:5.1f}%){suite_note} | cell={cid} ({time.monotonic() - self.t0:.1f}s elapsed)",
                        P.B_MAGENTA,
                        lane_override="BG-MC",
                    )


class WorkflowConsoleLogger:
    """Thread-safe, dual-lane, atomic-block colorful logger with plain-text audit file teeing."""

    def __init__(
        self,
        enable_color: Optional[bool] = None,
        log_file_path: Optional[Path] = None,
    ):
        if enable_color is None:
            if os.environ.get("NO_COLOR"):
                enable_color = False
            elif os.environ.get("FORCE_COLOR") or os.environ.get("CLICOLOR_FORCE"):
                enable_color = True
            else:
                enable_color = True
        self.enable_color = bool(enable_color)
        self._lock = threading.RLock()
        self._lane_local = threading.local()
        self._t0 = time.monotonic()
        self._log_file_path: Optional[Path] = None
        if log_file_path is not None:
            self.bind_log_file(log_file_path)

    def bind_log_file(self, log_file_path: Path) -> None:
        with self._lock:
            log_file_path.parent.mkdir(parents=True, exist_ok=True)
            self._log_file_path = log_file_path

    def get_thread_lane(self) -> str:
        return str(getattr(self._lane_local, "lane", "DERIVE"))

    def set_thread_lane(self, lane: str) -> None:
        self._lane_local.lane = str(lane or "DERIVE").upper()

    @contextlib.contextmanager
    def lane_context(self, lane: str) -> Iterator[None]:
        prev = self.get_thread_lane()
        self.set_thread_lane(lane)
        try:
            yield
        finally:
            self.set_thread_lane(prev)

    def create_bg_micro_mc_tracker(self, config_id: str, stream_log_path: Path) -> BackgroundMicroMCStreamTracker:
        return BackgroundMicroMCStreamTracker(self, config_id=config_id, stream_log_path=stream_log_path)

    def style(self, text: str, *codes: str) -> str:
        if not self.enable_color or not codes:
            return str(text)
        return f"{''.join(codes)}{text}{AnsiPalette.RESET}"

    def _ts_and_lane_prefix(self, lane_override: Optional[str] = None) -> str:
        now = _dt.datetime.now().strftime("%H:%M:%S.%f")[:-3]
        elapsed = time.monotonic() - self._t0
        ts = self.style(f"[{now} +{elapsed:6.1f}s]", AnsiPalette.DIM)
        lane = (lane_override or self.get_thread_lane()).upper()
        if lane == "BG-MC":
            lane_badge = self.style("[BG-MC ]", AnsiPalette.BOLD, AnsiPalette.B_MAGENTA)
        else:
            lane_badge = self.style(f"[{lane:<6}]", AnsiPalette.DIM, AnsiPalette.CYAN)
        return f"{ts} {lane_badge}"

    def _format_single(
        self,
        line: str,
        *,
        with_timestamp: bool = True,
        lane_override: Optional[str] = None,
    ) -> str:
        if not with_timestamp:
            return line
        return f"{self._ts_and_lane_prefix(lane_override)} {line}"

    def _emit_block(
        self,
        entries: Sequence[Union[str, Tuple[str, bool]]],
        *,
        default_with_timestamp: bool = True,
        lane_override: Optional[str] = None,
    ) -> None:
        """
        Atomically formats and writes one or more lines under a single RLock hold
        so concurrent `[DERIVE]` and `[BG-MC ]` threads never interleave mid-block.
        """
        with self._lock:
            out_chunks: List[str] = []
            plain_chunks: List[str] = []
            for item in entries:
                if isinstance(item, tuple):
                    text, with_ts = item
                else:
                    text, with_ts = item, default_with_timestamp
                rendered = self._format_single(text, with_timestamp=with_ts, lane_override=lane_override)
                out_chunks.append(rendered)
                plain_chunks.append(sanitize_public_log_text(strip_ansi(rendered)))

            if not out_chunks:
                return
            sys.stdout.write("\n".join(out_chunks) + "\n")
            sys.stdout.flush()
            if self._log_file_path is not None:
                try:
                    with self._log_file_path.open("a", encoding="utf-8") as f:
                        f.write("\n".join(plain_chunks) + "\n")
                except OSError:
                    pass

    def _emit(
        self,
        line: str,
        *,
        with_timestamp: bool = True,
        lane_override: Optional[str] = None,
    ) -> None:
        self._emit_block([(line, with_timestamp)], lane_override=lane_override)

    def rule(self, char: str = "═", width: int = 104, color: str = AnsiPalette.B_CYAN) -> None:
        self._emit(self.style(char * width, color), with_timestamp=False)

    def blank(self) -> None:
        self._emit("", with_timestamp=False)

    def info(
        self,
        tag: str,
        message: str,
        tag_color: str = AnsiPalette.B_CYAN,
        *,
        lane_override: Optional[str] = None,
    ) -> None:
        badge = self.style(f"[{tag}]", AnsiPalette.BOLD, tag_color)
        self._emit(f"{badge} {message}", lane_override=lane_override)

    def success(
        self,
        tag: str,
        message: str,
        *,
        lane_override: Optional[str] = None,
    ) -> None:
        badge = self.style(f"[{tag} ✓]", AnsiPalette.BOLD, AnsiPalette.B_GREEN)
        self._emit(f"{badge} {message}", lane_override=lane_override)

    def warn(
        self,
        tag: str,
        message: str,
        details: Optional[Iterable[str]] = None,
        *,
        lane_override: Optional[str] = None,
    ) -> None:
        badge = self.style(f"[{tag} ⚠]", AnsiPalette.BOLD, AnsiPalette.B_YELLOW)
        lines: List[Tuple[str, bool]] = [(f"{badge} {self.style(message, AnsiPalette.YELLOW)}", True)]
        if details:
            for d in details:
                for sub in str(d).splitlines()[:8]:
                    lines.append((f"    {self.style('│', AnsiPalette.YELLOW)} {self.style(sub, AnsiPalette.DIM)}", True))
        self._emit_block(lines, lane_override=lane_override)

    def error_box(
        self,
        title: str,
        message: str,
        details: Optional[Iterable[str]] = None,
        *,
        lane_override: Optional[str] = None,
    ) -> None:
        lines: List[Tuple[str, bool]] = [("", False)]
        border = self.style("╔" + "═" * 100 + "╗", AnsiPalette.BOLD, AnsiPalette.B_RED)
        lines.append((border, False))
        hdr = self.style(f"║  FATAL / DIAGNOSTIC ALERT: {title}", AnsiPalette.BOLD, AnsiPalette.B_RED)
        lines.append((hdr, False))
        sep = self.style("╟" + "─" * 100 + "╢", AnsiPalette.B_RED)
        lines.append((sep, False))
        for line in str(message).splitlines():
            lines.append((f"{self.style('║', AnsiPalette.B_RED)}  {self.style(line, AnsiPalette.B_WHITE)}", False))
        if details:
            lines.append((sep, False))
            for item in details:
                for sub in str(item).splitlines()[-25:]:
                    lines.append((f"{self.style('║', AnsiPalette.B_RED)}  {self.style(sub, AnsiPalette.YELLOW)}", False))
        ftr = self.style("╚" + "═" * 100 + "╝", AnsiPalette.BOLD, AnsiPalette.B_RED)
        lines.append((ftr, False))
        lines.append(("", False))
        self._emit_block(lines, lane_override=lane_override)

    # -------------------------------------------------------------------------
    # High-Level Workflow Banners & Summaries (All Multi-Line Atomic Blocks)
    # -------------------------------------------------------------------------
    def log_startup_banner(
        self,
        *,
        spec: Any,
        out_root: Path,
        total_expected_agents: int,
        primary_model: str,
        escalation_model: Optional[str],
        aux_model: str,
        max_workers: int,
        grid_summary: Dict[str, Any],
        skip_remote_gpu: bool,
        thinking_mode: str = "enabled",
        reasoning_effort: str = "max",
        async_micro_mc_enabled: bool = False,
        remote_cell_workers: int = 1,
    ) -> None:
        P = AnsiPalette
        route_badge = (
            self.style("GAUSSIAN_10_STEP (Closed Mean/Cov, Stop at Pole)", P.BOLD, P.B_GREEN)
            if spec.dmft_route == "GAUSSIAN_10_STEP"
            else self.style("NGQ_11_STEP (Single-Site Functional Quenched Cramér DMFT)", P.BOLD, P.B_MAGENTA)
        )
        if skip_remote_gpu:
            gpu_mode = self.style("SKIPPED (--skip-remote-gpu)", P.BOLD, P.B_YELLOW)
        else:
            pipe_tag = "Post-Stage1 Async Micro-MC + Stage4 Macro-Merge" if async_micro_mc_enabled else "Stage4 Full Synchronous"
            gpu_mode = self.style(
                f"ENABLED ({grid_summary['total_cells']} Conditions | {pipe_tag} | cell_workers={remote_cell_workers})",
                P.BOLD,
                P.B_GREEN,
            )
        effort_badge = self.style(f"thinking={thinking_mode}(effort={reasoning_effort})", P.BOLD, P.B_GREEN)

        rows = [
            ("Target RL Config", f"{self.style(spec.config_id, P.BOLD, P.B_CYAN)}  "
                                 f"Tuple=(Obj={spec.objective}, Solver={spec.solver}, Behav={spec.behavior}, "
                                 f"Sample={spec.sampling}, kc={spec.kc}, ka={spec.ka})"),
            ("DMFT Route", f"{route_badge}  |  Steps={spec.num_dmft_steps}  |  Micro Eqs={spec.expected_micro_eq_count}"),
            ("Active Flags", f"EmphaticTrace={spec.has_emphatic_trace}  |  AuxVector_y={spec.has_aux_y}  |  LearnedMultiplier_eta={spec.has_learned_eta}"),
            ("Agent Isolation", f"{self.style(str(total_expected_agents), P.BOLD, P.B_WHITE)} Stateless HTTPS Agents  |  "
                                f"shared_history_messages=0  |  max_parallel_workers={max_workers}"),
            ("LLM Routing", f"Primary={self.style(primary_model, P.B_CYAN)}  |  "
                            f"Escalation={self.style(str(escalation_model or primary_model), P.B_CYAN)}  |  "
                            f"Aux/Code={self.style(aux_model, P.B_BLUE)}  |  {effort_badge}"),
            ("GPU Matrix Grid", gpu_mode),
            ("Suite Breakdown", grid_summary["suite_breakdown_str"]),
            ("Output Directory", str(out_root)),
        ]
        lines: List[Tuple[str, bool]] = [
            ("", False),
            (self.style("═" * 104, P.B_CYAN), False),
            (
                self.style(
                    "  DMFT DERIVATION, FORMAL PROOF AND REVIEWED GPU GRID",
                    P.BOLD,
                    P.B_WHITE,
                ),
                False,
            ),
            (self.style("═" * 104, P.B_CYAN), False),
        ]
        for k, v in rows:
            key_s = self.style(f"  {k:<18}:", P.BOLD, P.CYAN)
            lines.append((f"{key_s} {v}", False))
        lines.append((self.style("─" * 104, P.CYAN), False))
        self._emit_block(lines)

    def log_stage_header(self, stage_label: str, title: str, subtitle: str = "") -> None:
        P = AnsiPalette
        lines: List[Tuple[str, bool]] = [
            ("", False),
            (self.style("┏" + "━" * 102 + "┓", P.B_BLUE), False),
            (f"┃  {self.style(f'[{stage_label}]', P.BOLD, P.B_CYAN)} {self.style(title, P.BOLD, P.B_WHITE)}", False),
        ]
        if subtitle:
            lines.append((f"┃     {self.style(subtitle, P.DIM)}", False))
        lines.append((self.style("┗" + "━" * 102 + "┛", P.B_BLUE), False))
        self._emit_block(lines)

    # -------------------------------------------------------------------------
    # Per-Agent Lifecycle Hooks (called by StatelessAgentEngine)
    # -------------------------------------------------------------------------
    def log_agent_dispatch(
        self,
        *,
        agent_id: str,
        stage: str,
        model: str,
        attempt: int,
        max_attempts: int,
        input_hash: str,
    ) -> None:
        P = AnsiPalette
        att_str = f"try {attempt}/{max_attempts}"
        att_styled = self.style(att_str, P.B_YELLOW if attempt > 1 else P.DIM)
        self._emit(
            f"  {self.style('→ [DISPATCH]', P.CYAN)} "
            f"{self.style(f'{agent_id:<40}', P.BOLD, P.WHITE)} "
            f"model={self.style(model, P.B_BLUE)} ({att_styled}) "
            f"in_sha={self.style(input_hash[:10], P.DIM)} ctx=isolated(0-hist)"
        )

    def log_agent_rejection(
        self,
        *,
        agent_id: str,
        attempt: int,
        max_attempts: int,
        model: str,
        diagnostic: str,
        will_escalate_to: Optional[str] = None,
    ) -> None:
        P = AnsiPalette
        esc = f" -> escalating next attempt to {self.style(will_escalate_to, P.BOLD, P.B_MAGENTA)}" if will_escalate_to else ""
        lines: List[Tuple[str, bool]] = [
            (
                f"  {self.style('✗ [GATEKEEPER REJECT]', P.BOLD, P.B_YELLOW)} "
                f"{self.style(agent_id, P.BOLD, P.YELLOW)} (attempt {attempt}/{max_attempts} on {model}){esc}",
                True,
            )
        ]
        raw_lines = [ln for ln in str(diagnostic).strip().splitlines() if ln.strip()]
        if len(raw_lines) <= 8:
            disp_lines = raw_lines
        else:
            disp_lines = [raw_lines[0], f"... ({len(raw_lines) - 7} intermediate lines) ..."] + raw_lines[-6:]
        for idx, line in enumerate(disp_lines):
            prefix = "reason: " if idx == 0 else "        "
            lines.append((f"      {self.style('↳ ' + prefix, P.YELLOW)}{self.style(compact_preview(line, 125), P.WHITE)}", True))
        self._emit_block(lines)

    def log_agent_locked_repair(self, *, agent_id: str, reason: str) -> None:
        P = AnsiPalette
        self._emit(
            f"  {self.style('⚙ [LOCKED-REPAIR]', P.BOLD, P.B_MAGENTA)} "
            f"{self.style(agent_id, P.B_MAGENTA)} engaging reference contract anchor after retries "
            f"({compact_preview(reason, 76)})"
        )

    def log_agent_certified(
        self,
        *,
        agent_id: str,
        model: str,
        attempt: int,
        prompt_tokens: int,
        completion_tokens: int,
        latency_sec: float,
        output_hash: str,
        validator_notes: str,
    ) -> None:
        P = AnsiPalette
        tok_str = f"{prompt_tokens}+{completion_tokens} tok"
        self._emit(
            f"  {self.style('✓ [CERTIFIED]', P.BOLD, P.B_GREEN)} "
            f"{self.style(f'{agent_id:<40}', P.BOLD, P.B_WHITE)} "
            f"{self.style(f'{latency_sec:5.2f}s', P.B_CYAN)} | "
            f"tries={attempt} | {self.style(tok_str, P.DIM)} | "
            f"out_sha={self.style(output_hash[:10], P.DIM)} | "
            f"{self.style(compact_preview(validator_notes, 68), P.GREEN)}"
        )

    # -------------------------------------------------------------------------
    # Stage-Specific Mathematical, Formal & Async Micro-MC Summaries (Atomic Blocks)
    # -------------------------------------------------------------------------
    def log_micro_equations_summary(self, micro_res: Dict[str, Any]) -> None:
        P = AnsiPalette
        eqs = micro_res.get("equations", [])
        badge = self.style("[STAGE-1 DIGEST]", P.BOLD, P.B_GREEN)
        lines: List[Tuple[str, bool]] = [
            (f"{badge} Certified {len(eqs)} 1-to-1 Initial Microscopic RL Equations:", True)
        ]
        for eq in eqs:
            eid = self.style(f"{str(eq.get('eq_id', '?')):<4}", P.BOLD, P.B_CYAN)
            role = self.style(f"{eq.get('role', ''):<36}", P.WHITE)
            ltx = self.style(compact_preview(eq.get("latex", ""), 72), P.DIM)
            lines.append((f"    • {eid} {role} :: {ltx}", True))
        self._emit_block(lines)

    def log_math_steps_summary(self, math_results: List[Dict[str, Any]]) -> None:
        P = AnsiPalette
        total_checks = sum(len(r.get("wolfram_checks", [])) for r in math_results)
        badge = self.style("[STAGE-2 DIGEST]", P.BOLD, P.B_GREEN)
        lines: List[Tuple[str, bool]] = [
            (
                f"{badge} Certified {len(math_results)} DMFT Derivation Steps & {total_checks} Wolfram Symbolic AssertZero Identities:",
                True,
            )
        ]
        for r in math_results:
            sc = self.style(f"{str(r.get('step_code', '?')):<7}", P.BOLD, P.B_CYAN)
            title = self.style(f"{compact_preview(r.get('title', ''), 38):<38}", P.WHITE)
            raw_checks = r.get("wolfram_checks", [])
            n_chk = len(raw_checks)
            chk_tags = ", ".join(
                (str(c.get("tag", "?")) if isinstance(c, dict) else str(c))
                for c in raw_checks[:3]
            )
            if n_chk > 3:
                chk_tags += f", +{n_chk - 3} more"
            wls_badge = self.style(f"[WLS {n_chk}/{n_chk} PASS: {chk_tags}]", P.B_GREEN)
            ltx_prev = self.style(compact_preview(r.get("conclusion_latex", ""), 58), P.DIM)
            lines.append((f"    • {sc} {title} {wls_badge}", True))
            lines.append((f"        └─ formula: {ltx_prev}", True))
        self._emit_block(lines)

    def log_formal_stage_summary(
        self,
        *,
        prover_name: str,
        step_records: List[Dict[str, Any]],
        master_file: str,
        log_file: str,
        zero_obligation_badge: str,
    ) -> None:
        P = AnsiPalette
        badge = self.style(f"[{prover_name} DIGEST]", P.BOLD, P.B_GREEN)
        lines: List[Tuple[str, bool]] = [
            (
                f"{badge} All {len(step_records)} Step Theorems + MasterChain Kernel-Checked ({zero_obligation_badge}):",
                True,
            )
        ]
        for r in step_records:
            sc = self.style(f"{r['step_code']:<7}", P.BOLD, P.B_CYAN)
            thm = self.style(f"{r['theorem_name']:<48}", P.B_WHITE)
            extra = f"(+{len(r.get('all_theorems', [])) - 1} helper lemmas)" if len(r.get("all_theorems", [])) > 1 else ""
            lines.append((f"    • {sc} theorem {thm} {self.style('KERNEL OK', P.B_GREEN)} {self.style(extra, P.DIM)}", True))
        lines.append((f"    ★ Master Chain : {self.style(master_file, P.CYAN)}", True))
        lines.append((f"    ★ Audit Log    : {self.style(log_file, P.DIM)}", True))
        self._emit_block(lines)

    def log_async_micro_mc_digest(self, async_report: Dict[str, Any]) -> None:
        P = AnsiPalette
        badge = self.style("[ASYNC MICRO-MC CACHE DIGEST ✓]", P.BOLD, P.B_MAGENTA)
        cached_ok = bool(async_report.get("remote_cache_ready", False))
        status_s = (
            self.style("REMOTE GPU CACHE VERIFIED & READY FOR MACRO-MERGE", P.BOLD, P.B_GREEN)
            if cached_ok
            else self.style("LOCAL MICRO CODE READY (REMOTE WILL RUN FULL MODE)", P.BOLD, P.B_YELLOW)
        )
        wait_s = self.style(f"{float(async_report.get('stage4_join_wait_sec', 0.0)):.2f}s", P.B_CYAN)
        saved_s = self.style(f"{float(async_report.get('overlapped_saved_sec', 0.0)):.2f}s", P.BOLD, P.B_GREEN)
        sha_s = self.style(str(async_report.get("micro_code_sha256", ""))[:12], P.DIM)
        lines: List[Tuple[str, bool]] = [
            (f"{badge} {status_s}", True),
            (
                f"    • Micro Code Synthesis : {float(async_report.get('code_synth_sec', 0.0)):.2f}s  |  "
                f"Remote 104-Cond 10k-MC Wall = {float(async_report.get('remote_mc_wall_sec', 0.0)):.2f}s  |  "
                f"Stage-4 Join Wait = {wait_s}",
                True,
            ),
            (
                f"    • Overlapped Savings   : ~{saved_s} "
                f"of GPU Monte Carlo hidden behind Stages 2 & 3  |  "
                f"micro_sha256={sha_s}",
                True,
            ),
            (
                f"    • Full BG-MC Stream Log: {self.style(str(async_report.get('stream_log_path', '')), P.CYAN)}",
                True,
            ),
        ]
        self._emit_block(lines)

    # -------------------------------------------------------------------------
    # Live Stage-4 Remote GPU Stream Formatter (Foreground Macro-Merge / Full)
    # -------------------------------------------------------------------------
    def log_remote_gpu_stream_line(self, raw_line: str) -> None:
        P = AnsiPalette
        line = raw_line.rstrip("\r\n")
        if not line.strip():
            return
        s = line.strip()

        if s.startswith("=== [") or s.startswith("==="):
            self._emit(f"  {self.style('[GPU-SERVER]', P.BOLD, P.B_MAGENTA)} {self.style(s, P.BOLD, P.B_CYAN)}")
            return
        if s.startswith("Device:") or s.startswith("Micro-MC Cache:"):
            self._emit(f"  {self.style('[GPU-HW]', P.BOLD, P.B_BLUE)} {self.style(s, P.B_WHITE)}")
            return
        if s.startswith("--- [Suite"):
            self._emit(f"  {self.style(s, P.BOLD, P.B_BLUE)}")
            return
        if s.startswith("[CL"):
            self._emit(f"    {self.style('◆', P.B_CYAN)} {self.style(s, P.CYAN)}")
            return
        if s.startswith("[WARN") or "Warning" in s or "Traceback" in s or "Error" in s:
            self._emit(f"  {self.style('[GPU-ALERT]', P.BOLD, P.B_YELLOW)} {self.style(s, P.YELLOW)}")
            return

        if re.match(r"^\[\d+/\d+\]", s):
            if "HIGH_N_GLOBAL_C2" in s:
                reg_col = P.B_GREEN
            elif "TRACE_SUPERCRIT" in s:
                reg_col = P.B_YELLOW
            elif "INNATE_NARROW_MU_POLE" in s or "DYNAMIC_GAUSS_POLE" in s:
                reg_col = P.B_RED
            elif "LOW_DIM" in s:
                reg_col = P.B_CYAN
            elif "STEPSIZE" in s:
                reg_col = P.B_MAGENTA
            else:
                reg_col = P.WHITE

            parts = s.split("|")
            if len(parts) >= 3:
                head = self.style(parts[0].strip(), P.BOLD, P.B_WHITE)
                reg = self.style(parts[1].strip(), P.BOLD, reg_col)
                rest = " | ".join(p.strip() for p in parts[2:])
                self._emit(f"    {head} | {reg} | {rest}")
            else:
                self._emit(f"    {self.style(s, reg_col)}")
            return

        self._emit(f"  {self.style('[GPU]', P.DIM)} {s}")

    def log_final_dashboard(
        self,
        *,
        run_manifest: Dict[str, Any],
        isolation_manifest: Dict[str, Any],
        gpu_summary: Optional[Dict[str, Any]],
    ) -> None:
        P = AnsiPalette
        cid = run_manifest["config_id"]
        wall = run_manifest["total_wall_seconds"]
        status = str(run_manifest.get("review_status", "review status unavailable")).replace("_", " ").upper()
        lines: List[Tuple[str, bool]] = [
            ("", False),
            (self.style("═" * 104, P.B_GREEN), False),
            (
                self.style(
                    f"  {cid}  |  {status}  |  {wall:.2f}s elapsed",
                    P.BOLD,
                    P.B_GREEN,
                ),
                False,
            ),
            (self.style("─" * 104, P.GREEN), False),
        ]

        n_ag = isolation_manifest["total_independent_agents_invoked"]
        p_tok = isolation_manifest["total_prompt_tokens"]
        c_tok = isolation_manifest["total_completion_tokens"]
        lines.append((
            f"  • {self.style('Stateless Agents Invoked   :', P.BOLD, P.WHITE)} "
            f"{self.style(str(n_ag), P.BOLD, P.B_CYAN)} independent agents "
            f"(zero_memory_sharing={self.style(str(isolation_manifest['zero_memory_sharing_enforced']), P.B_GREEN)}, "
            f"tokens={p_tok:,} prompt + {c_tok:,} completion)",
            False,
        ))

        overlap = run_manifest.get("async_micro_mc_overlap_metrics")
        if isinstance(overlap, dict) and overlap.get("enabled"):
            lines.append((
                f"  • {self.style('Async Micro-MC Pipelining  :', P.BOLD, P.WHITE)} "
                f"Micro-MC GPU={overlap.get('remote_mc_wall_sec', 0.0)}s + Macro-Merge GPU={overlap.get('stage4_macro_merge_wall_sec', 0.0)}s "
                f"(saved ~{self.style(str(overlap.get('overlapped_saved_sec', 0.0)) + 's', P.B_GREEN)} behind Stages 2-3)",
                False,
            ))

        costs = run_manifest.get("estimated_model_cost") or {}
        if "total" in costs:
            total = costs["total"]
            calls = " | ".join(f"{name}={costs[name]['records']}" for name in ("openai", "deepseek") if name in costs)
            lines.append((f"  • Model usage  {calls} | known estimate USD {total['known_estimate_usd']:.6f} "
                          f"| unpriced records={total['unpriced_records']}", False))

        if gpu_summary and gpu_summary.get("aggregate_metrics"):
            agg = gpu_summary["aggregate_metrics"]

            def pct(key: str) -> str:
                value = agg.get(key)
                return "n/a" if value is None else f"{value:.5g}%"

            lines.extend([
                (f"  • GPU grid  {gpu_summary['total_grid_conditions']} conditions on {gpu_summary.get('gpu_device')} "
                 f"| {gpu_summary.get('total_gpu_wall_seconds')}s | {gpu_summary.get('return_protocol', 'legacy')}", False),
                (f"      ├─ Empty windows  checkpoints={agg['no_checkpoint_in_window']} | "
                 f"returns={agg['no_return_in_window']}", False),
                (f"      ├─ Numerical failures  micro={agg['micro_numerical_failures']} | "
                 f"macro={agg['macro_numerical_failures']}", False),
                (f"      ├─ S1 window medians  mean L2={pct('env_feature_4x4_median_dyn_l2_err_pct')} | "
                 f"noise Frob={pct('env_feature_4x4_median_noise_full_matrix_err_pct')} | "
                 f"return L2={pct('env_feature_4x4_median_return_l2_err_pct')}", False),
                (f"      ├─ High-N global C2 ({agg['c2_satisfied_cells_count']} cells)  "
                 f"mean L2={pct('c2_satisfied_median_dyn_l2_err_pct')} | "
                 f"noise Frob={pct('c2_satisfied_median_noise_full_matrix_err_pct')}", False),
                (f"      ├─ Supercritical or pole ({agg['c2_violated_or_finite_Tmax_cells_count']} cells)  "
                 f"window mean L2={pct('c2_violated_pre_Tmax_median_dyn_l2_err_pct')} | "
                 f"noise Frob={pct('c2_violated_pre_Tmax_median_noise_full_matrix_err_pct')}", False),
                (f"      └─ S7 matched-rank full-horizon mean L2={pct('low_dim_matched_gram_median_dyn_err_pct')} | "
                 f"contrast lines={agg['contrast_lines_evaluated_count']}", False),
            ])

        deliv = run_manifest.get("deliverables", {})
        lines.append((f"  • {self.style('Run Artifacts              :', P.BOLD, P.WHITE)}", False))
        for k, path_val in deliv.items():
            if path_val:
                lines.append((f"      ├─ {k:<28}: {self.style(str(path_val), P.CYAN)}", False))
        lines.append((self.style("═" * 104, P.B_GREEN), False))
        lines.append(("", False))
        self._emit_block(lines)
