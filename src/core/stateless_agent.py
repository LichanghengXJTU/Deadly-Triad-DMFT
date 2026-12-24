"""
Zero-Memory-Sharing Stateless Multi-Agent Invocation Engine (`core/stateless_agent.py`).

Enforces strict isolation across all 30+ agents in the DMFT workflow:
  1. Every agent call uses an independent HTTPS request with a fresh 2-message context
     ([system, user]) — ZERO chat history or memory carryover between agents.
  2. Every agent output must conform to a strict JSON contract AND pass deterministic
     domain gatekeepers (SymbolValidator, DMFTStructuralValidator, WolframValidator,
     LeanValidator, CoqValidator, CodeValidator, or LatexPdfValidator) before acceptance.
  3. By default (`allow_locked_fallback=False`), pre-baked `fallback_builder` answer
     substitution is strictly disabled so every agent must genuinely synthesize and
     self-repair its own output under gatekeeper diagnostics.
  4. Multi-terminal resilience: 6-attempt jittered exponential backoff on HTTP 429/5xx
     and transient socket timeouts so 5+ concurrent workflow terminals share API bandwidth
     smoothly without spurious drops.
  5. Emits thread-safe, dual-lane (`[DERIVE]` / `[BG-MC ]`) lifecycle events to
     `WorkflowConsoleLogger` and records cryptographic SHA-256 hashes in
     `00_audit/agent_isolation_manifest.json`.
"""
from __future__ import annotations

import hashlib
import inspect
import json
import os
import random
import re
import ssl
import subprocess
import tempfile
import threading
import time
import urllib.error
import urllib.request
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

from core.console_logger import WorkflowConsoleLogger
from core.usage import UsageLedger


def _sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def _validation_binding(validator: Callable) -> dict:
    """The code validators close over the actual skeleton and paired micro implementation."""
    scope = inspect.getclosurevars(validator).nonlocals if inspect.isfunction(validator) else {}
    binding = {key: _sha256_text(scope[key]) for key in ("bound_micro", "bound_macro") if key in scope}
    micro = scope.get("certified_micro_code_path")
    if micro is not None and micro.is_file():
        binding["paired_micro"] = hashlib.sha256(micro.read_bytes()).hexdigest()
    return binding


def _usage_stamp(ledger: UsageLedger, agent: str, model: str, prompt: int, completion: int,
                 expected: Optional[str] = None) -> str:
    """Bind the draft to a recorded provider response without altering the billing log."""
    with ledger.lock:
        for line in reversed(ledger.path.read_text(encoding="utf-8").splitlines()):
            if expected is not None and _sha256_text(line) != expected:
                continue
            row = json.loads(line)
            if (row["provider"], row["agent"], row["model"]) == ("deepseek", agent, model):
                if (row["input_tokens"] or 0, row["output_tokens"] or 0) == (prompt, completion):
                    return _sha256_text(line)
                break
    raise ValueError("Pending validation lacks a matching model usage record")


def _save_pending(path: Path, record: dict) -> None:
    # Both the private directory and the extension keep model drafts out of publications.
    path.parent.mkdir(mode=0o700, exist_ok=True)
    data = json.dumps(record, ensure_ascii=False)
    with tempfile.NamedTemporaryFile(dir=path.parent, mode="w", encoding="utf-8", delete=False) as stream:
        tmp = Path(stream.name)
        try:
            os.fchmod(stream.fileno(), 0o600)
            stream.write(_sha256_text(data) + "\n" + data)
            stream.flush()
            tmp.replace(path)
        finally:
            tmp.unlink(missing_ok=True)


def _load_pending(path: Path, ledger: UsageLedger, agent: str) -> dict:
    if path.is_symlink() or path.stat().st_mode & 0o077:
        raise ValueError("Unsafe pending validation file")
    checksum, _, data = path.read_text(encoding="utf-8").partition("\n")
    if checksum != _sha256_text(data):
        raise ValueError("Corrupt pending validation record")
    record = json.loads(data)
    if record["binding"] != path.stem:
        raise ValueError("Mismatched pending validation provenance")
    _usage_stamp(ledger, agent, record["model"], record["prompt"], record["completion"], record["usage"])
    return record


def _extract_json_object(raw_text: str) -> Dict[str, Any]:
    text = raw_text.strip()
    if text.startswith("```"):
        text = re.sub(r"^```(?:json)?\s*", "", text)
        text = re.sub(r"\s*```$", "", text).strip()
    try:
        obj = json.loads(text)
        if isinstance(obj, dict):
            return obj
    except json.JSONDecodeError:
        pass
    start = text.find("{")
    end = text.rfind("}")
    if start != -1 and end != -1 and end > start:
        obj = json.loads(text[start : end + 1])
        if isinstance(obj, dict):
            return obj
    raise ValueError(f"Agent response is not a valid JSON object: {raw_text[:300]}")


@dataclass
class AgentAuditRecord:
    agent_id: str
    stage: str
    role: str
    model: str
    thinking_mode: str
    reasoning_effort: str
    isolated_context: bool
    shared_history_messages: int
    used_locked_fallback: bool
    attempt_count: int
    input_sha256: str
    system_prompt_sha256: str
    output_sha256: str
    prompt_tokens: int
    completion_tokens: int
    latency_seconds: float
    validator_passed: bool
    validator_notes: str


class StatelessAgentEngine:
    def __init__(
        self,
        base_url: str,
        api_key: str,
        default_model: str = "deepseek-flash",
        escalation_model: Optional[str] = "deepseek-flash",
        temperature: float = 0.0,
        thinking_mode: str = "enabled",
        reasoning_effort: str = "max",
        max_tokens: Optional[int] = 65536,
        timeout_seconds: int = 360,
        max_repair_retries: int = 4,
        allow_locked_fallback: bool = False,
        logger: Optional[WorkflowConsoleLogger] = None,
        ledger: Optional[UsageLedger] = None,
    ):
        self.base_url = base_url.rstrip("/")
        self.api_key = api_key
        self.default_model = default_model
        self.escalation_model = escalation_model
        self.temperature = float(temperature)
        self.thinking_mode = str(thinking_mode or "enabled").strip().lower()
        self.reasoning_effort = str(reasoning_effort or "max").strip().lower()
        self.max_tokens = int(max_tokens) if max_tokens is not None else None
        self.timeout_seconds = int(timeout_seconds)
        self.max_repair_retries = int(max_repair_retries)
        self.allow_locked_fallback = bool(allow_locked_fallback)
        self.logger = logger
        self.ledger = ledger
        self._audit_lock = threading.Lock()
        self._audit_records: List[AgentAuditRecord] = []

        self._ssl_ctx = ssl.create_default_context()
        for cert_candidate in ("/opt/homebrew/etc/openssl@3/cert.pem", "/etc/ssl/cert.pem"):
            if Path(cert_candidate).exists():
                self._ssl_ctx.load_verify_locations(cafile=cert_candidate)
                break

    def _raw_stateless_http_call(
        self,
        agent_id: str,
        model: str,
        system_prompt: str,
        user_content: str,
        effort_override: Optional[str] = None,
    ) -> Tuple[str, int, int, str]:
        active_effort = effort_override or self.reasoning_effort
        payload: Dict[str, Any] = {
            "model": model,
            "response_format": {"type": "json_object"},
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_content},
            ],
        }
        if self.thinking_mode in ("enabled", "disabled"):
            payload["thinking"] = {"type": self.thinking_mode}
        if self.thinking_mode == "enabled":
            if active_effort in ("low", "high", "max"):
                payload["reasoning_effort"] = active_effort
        else:
            payload["temperature"] = self.temperature
        if self.max_tokens is not None and self.max_tokens > 0:
            payload["max_tokens"] = self.max_tokens

        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        url = f"{self.base_url}/chat/completions"
        last_err: Optional[Exception] = None
        max_net_tries = 6
        for net_try in range(max_net_tries):
            if isinstance(self.ledger, UsageLedger):
                self.ledger.check_pending_review()
            req = urllib.request.Request(
                url,
                data=body,
                headers={
                    "Authorization": f"Bearer {self.api_key}",
                    "Content-Type": "application/json",
                    "Accept": "application/json",
                    "Connection": "close",
                },
                method="POST",
            )
            try:
                with urllib.request.urlopen(req, timeout=self.timeout_seconds, context=self._ssl_ctx) as resp:
                    resp_json = json.loads(resp.read().decode("utf-8"))
                if self.ledger:
                    self.ledger.record("deepseek", model, agent_id, resp_json.get("usage") or {},
                                       resp_json.get("created"), resp_json.get("model"))
                choice0 = resp_json["choices"][0]
                finish_reason = str(choice0.get("finish_reason") or "")
                msg = choice0["message"].get("content") or ""
                usage = resp_json.get("usage", {})
                p_tok = int(usage.get("prompt_tokens", 0))
                c_tok = int(usage.get("completion_tokens", 0))
                if finish_reason == "length":
                    raise RuntimeError(
                        f"OUTPUT_TRUNCATED_AT_MAX_TOKENS (finish_reason=length, completion_tokens={c_tok}): "
                        "Reasoning chain consumed too much of the max_tokens budget, truncating or exhausting the JSON output. "
                        "Keep JSON summary strings concise (1-2 sentences) and write clean, compact code/proofs without verbose comments!"
                    )
                if not msg.strip():
                    raise RuntimeError(
                        f"API returned empty/whitespace JSON content (finish_reason={finish_reason}, completion_tokens={c_tok})"
                    )
                return (
                    msg,
                    p_tok,
                    c_tok,
                    finish_reason,
                )
            except urllib.error.HTTPError as exc:
                err_body = ""  # Providers can echo secrets in authentication errors.
                last_err = RuntimeError(f"HTTP {exc.code} ({exc.reason}): {err_body}")
                # Do not blindly network-retry permanent client errors like 400/401/403 (except 408/409/429)
                if 400 <= exc.code < 500 and exc.code not in (408, 409, 429):
                    raise last_err
                backoff_s = min(32.0, 2.0 * (1.75 ** net_try)) + random.uniform(0.3, 1.8)
                if self.logger is not None:
                    self.logger.warn(
                        "HTTP-RETRY",
                        f"{agent_id} transient HTTP {exc.code} on network try {net_try + 1}/{max_net_tries} ({model}); backing off {backoff_s:.1f}s",
                        [err_body] if err_body else None,
                    )
                time.sleep(backoff_s)
            except Exception as exc:
                err_str = str(exc)
                if self.ledger and isinstance(exc, (OSError, urllib.error.URLError)):
                    self.ledger.record("deepseek", model, agent_id, {})
                if "OUTPUT_TRUNCATED_AT_MAX_TOKENS" in err_str:
                    raise
                last_err = exc
                backoff_s = min(28.0, 1.8 * (1.65 ** net_try)) + random.uniform(0.3, 1.5)
                if self.logger is not None:
                    self.logger.warn(
                        "NET-RETRY",
                        f"{agent_id} network/stream error on try {net_try + 1}/{max_net_tries} ({model}): {exc}; backing off {backoff_s:.1f}s",
                    )
                time.sleep(backoff_s)
        raise RuntimeError(f"Stateless API call failed after {max_net_tries} network attempts: {last_err}")

    def invoke_validated_agent(
        self,
        *,
        agent_id: str,
        stage: str,
        role: str,
        system_prompt: str,
        input_payload: Dict[str, Any],
        validator_fn: Callable[[Dict[str, Any]], Tuple[bool, str, Optional[Dict[str, Any]]]],
        model: Optional[str] = None,
        fallback_builder: Optional[Callable[[str], Dict[str, Any]]] = None,
    ) -> Dict[str, Any]:
        """
        Executes a strictly isolated, stateless agent call with deterministic gatekeeper validation.
        `validator_fn(parsed_dict)` returns `(ok, diagnostic_msg, normalized_dict_or_None)`.
        """
        chosen_model = model or self.default_model
        t0 = time.monotonic()
        total_prompt_toks = 0
        total_comp_toks = 0

        base_input_str = json.dumps(input_payload, ensure_ascii=False, indent=2)
        input_hash = _sha256_text(base_input_str)
        sys_hash = _sha256_text(system_prompt)

        current_input = dict(input_payload)
        rejection_history: List[str] = []
        last_diag = ""
        last_raw_preview = ""
        max_attempts = self.max_repair_retries + 1

        pending_path = None
        pending = None
        first_attempt = 1
        if isinstance(self.ledger, UsageLedger):
            self.ledger.check_pending_review()
            audit = self.ledger.path.parent
            binding = _sha256_text(json.dumps([
                audit.parent.name, agent_id, stage, role, sys_hash, input_hash, self.base_url,
                chosen_model, self.escalation_model, self.thinking_mode, self.reasoning_effort,
                self.temperature, self.max_tokens,
            ]))
            pending_path = audit / ".cluster_state" / f"{binding}.pending"
            if pending_path.exists():
                pending = _load_pending(pending_path, self.ledger, agent_id)
                first_attempt = pending["attempt"]
                expected_model = (self.escalation_model if first_attempt > 1 else None) or chosen_model
                if (not 1 <= first_attempt <= max_attempts or pending["model"] != expected_model
                        or pending["semantics"] != _validation_binding(validator_fn)):
                    raise ValueError("Pending draft has a different validator binding or model")
                if first_attempt > 1:
                    current_input["_gatekeeper_rejection_diagnostic"] = pending["repair"]
                    rejection_history = pending["repair"]["prior_rejections"]
                if _sha256_text(json.dumps(current_input, ensure_ascii=False, indent=2)) != pending["request"]:
                    raise ValueError("Different pending validation request")
                total_prompt_toks = pending["prior_prompt"]
                total_comp_toks = pending["prior_completion"]
                t0 -= pending["elapsed"]

        for attempt in range(first_attempt, max_attempts + 1):
            if isinstance(self.ledger, UsageLedger):
                self.ledger.check_pending_review()
            active_model = (
                self.escalation_model
                if (attempt >= 2 and self.escalation_model)
                else chosen_model
            )
            effort_override: Optional[str] = None
            if self.logger is not None and pending is None:
                self.logger.log_agent_dispatch(
                    agent_id=agent_id,
                    stage=stage,
                    model=active_model,
                    attempt=attempt,
                    max_attempts=max_attempts,
                    input_hash=input_hash,
                )
            user_str = json.dumps(current_input, ensure_ascii=False, indent=2)
            validating = False
            try:
                if pending is not None:
                    raw_out, p_tok, c_tok = pending["raw"], pending["prompt"], pending["completion"]
                else:
                    raw_out, p_tok, c_tok, _finish = self._raw_stateless_http_call(
                        agent_id, active_model, system_prompt, user_str, effort_override=effort_override,
                    )
                total_prompt_toks += p_tok
                total_comp_toks += c_tok
                last_raw_preview = raw_out[:24000]
                parsed = _extract_json_object(raw_out)
                validating = True
                ok, diag, normalized = validator_fn(parsed)
                validating = False
                if ok:
                    final_out = normalized if normalized is not None else parsed
                    out_str = json.dumps(final_out, ensure_ascii=False, sort_keys=True)
                    out_hash = _sha256_text(out_str)
                    lat = round(time.monotonic() - t0, 3)
                    rec = AgentAuditRecord(
                        agent_id=agent_id,
                        stage=stage,
                        role=role,
                        model=active_model,
                        thinking_mode=self.thinking_mode,
                        reasoning_effort=effort_override or self.reasoning_effort,
                        isolated_context=True,
                        shared_history_messages=0,
                        used_locked_fallback=False,
                        attempt_count=attempt,
                        input_sha256=input_hash,
                        system_prompt_sha256=sys_hash,
                        output_sha256=out_hash,
                        prompt_tokens=total_prompt_toks,
                        completion_tokens=total_comp_toks,
                        latency_seconds=lat,
                        validator_passed=True,
                        validator_notes=diag,
                    )
                    with self._audit_lock:
                        self._audit_records = [r for r in self._audit_records if r.agent_id != agent_id]
                        self._audit_records.append(rec)
                    if self.logger is not None:
                        self.logger.log_agent_certified(
                            agent_id=agent_id,
                            model=active_model,
                            attempt=attempt,
                            prompt_tokens=total_prompt_toks,
                            completion_tokens=total_comp_toks,
                            latency_sec=lat,
                            output_hash=out_hash,
                            validator_notes=diag,
                        )
                    return final_out
                last_diag = diag
            except Exception as exc:
                if validating and isinstance(exc, subprocess.TimeoutExpired):
                    # A local deadline says nothing about the mathematical validity of the answer.
                    # Retain only a real, billed response. No fallback or repair is authorized.
                    if pending_path is not None and pending is None:
                        _save_pending(pending_path, dict(
                            binding=pending_path.stem, semantics=_validation_binding(validator_fn),
                            model=active_model, attempt=attempt, elapsed=time.monotonic() - t0,
                            request=_sha256_text(user_str), repair=current_input.get("_gatekeeper_rejection_diagnostic"),
                            raw=raw_out, prompt=p_tok, completion=c_tok,
                            prior_prompt=total_prompt_toks - p_tok, prior_completion=total_comp_toks - c_tok,
                            usage=_usage_stamp(self.ledger, agent_id, active_model, p_tok, c_tok),
                        ))
                    raise subprocess.TimeoutExpired(f"{agent_id} validation", exc.timeout) from None
                validating = False
                last_diag = f"JSON/Execution Error: {exc}"
            finally:
                if pending is not None and not validating:
                    pending_path.unlink()
                    pending = None

            rejection_history.append(f"[Attempt {attempt}] {last_diag}")
            next_esc = (
                self.escalation_model
                if (attempt == 1 and self.escalation_model and self.escalation_model != active_model and attempt < max_attempts)
                else None
            )
            if self.logger is not None:
                self.logger.log_agent_rejection(
                    agent_id=agent_id,
                    attempt=attempt,
                    max_attempts=max_attempts,
                    model=active_model,
                    diagnostic=last_diag,
                    will_escalate_to=next_esc,
                )

            current_input = dict(input_payload)
            current_input["_gatekeeper_rejection_diagnostic"] = {
                "failed_attempt": attempt,
                "latest_error": last_diag,
                "prior_rejections": rejection_history[-3:],
                "previous_draft_full_or_excerpt": last_raw_preview,
                "mandatory_action": (
                    "Inspect `previous_draft_full_or_excerpt` and repair the exact mathematical, symbolic, formal, "
                    "or AST/runtime violation reported in `latest_error` without introducing broad try/except blocks "
                    "or dropping any active sectors, symbol registry rules, or compiler constraints."
                ),
            }

        if self.allow_locked_fallback and fallback_builder is not None:
            if self.logger is not None:
                self.logger.log_agent_locked_repair(agent_id=agent_id, reason=last_diag)
            fb_out = fallback_builder(last_diag)
            ok, diag, normalized = validator_fn(fb_out)
            if ok:
                final_out = normalized if normalized is not None else fb_out
                out_str = json.dumps(final_out, ensure_ascii=False, sort_keys=True)
                out_hash = _sha256_text(out_str)
                lat = round(time.monotonic() - t0, 3)
                rec = AgentAuditRecord(
                    agent_id=agent_id,
                    stage=stage,
                    role=role,
                    model=f"{chosen_model}+locked_repair",
                    thinking_mode=self.thinking_mode,
                    reasoning_effort=self.reasoning_effort,
                    isolated_context=True,
                    shared_history_messages=0,
                    used_locked_fallback=True,
                    attempt_count=max_attempts,
                    input_sha256=input_hash,
                    system_prompt_sha256=sys_hash,
                    output_sha256=out_hash,
                    prompt_tokens=total_prompt_toks,
                    completion_tokens=total_comp_toks,
                    latency_seconds=lat,
                    validator_passed=True,
                    validator_notes=f"Certified after locked constraint repair: {diag}",
                )
                with self._audit_lock:
                    self._audit_records = [r for r in self._audit_records if r.agent_id != agent_id]
                    self._audit_records.append(rec)
                if self.logger is not None:
                    self.logger.log_agent_certified(
                        agent_id=agent_id,
                        model=f"{chosen_model}+locked_repair",
                        attempt=max_attempts,
                        prompt_tokens=total_prompt_toks,
                        completion_tokens=total_comp_toks,
                        latency_sec=lat,
                        output_hash=out_hash,
                        validator_notes=f"Certified via locked repair: {diag}",
                    )
                return final_out
            last_diag = f"{last_diag}\n[Locked-Repair Validator Error]: {diag}"

        if self.logger is not None:
            self.logger.error_box(
                f"Gatekeeper Validation Exhausted for {agent_id}",
                f"Stage: {stage} | Role: {role}",
                [last_diag],
            )
        raise RuntimeError(f"[{agent_id}] Failed gatekeeper validation after all {max_attempts} attempts. Last diagnostic: {last_diag}")

    def record_verified_checkpoint_agent(
        self,
        *,
        agent_id: str,
        stage: str,
        role: str,
        output_text: str,
        validator_notes: str,
        prompt_tokens: int = 0,
        completion_tokens: int = 0,
        latency_seconds: float = 0.0,
        attempt_count: int = 1,
    ) -> None:
        out_hash = _sha256_text(output_text)
        rec = AgentAuditRecord(
            agent_id=agent_id,
            stage=stage,
            role=role,
            model=self.default_model,
            thinking_mode=self.thinking_mode,
            reasoning_effort=self.reasoning_effort,
            isolated_context=True,
            shared_history_messages=0,
            used_locked_fallback=False,
            attempt_count=attempt_count,
            input_sha256=_sha256_text(f"{agent_id}:{stage}"),
            system_prompt_sha256=_sha256_text(role),
            output_sha256=out_hash,
            prompt_tokens=prompt_tokens,
            completion_tokens=completion_tokens,
            latency_seconds=latency_seconds,
            validator_passed=True,
            validator_notes=f"[Re-Verified Checkpoint] {validator_notes}",
        )
        with self._audit_lock:
            self._audit_records = [r for r in self._audit_records if r.agent_id != agent_id]
            self._audit_records.append(rec)

    def export_audit_manifest(self, dest_path: Path, config_id: str, dmft_route: str) -> Dict[str, Any]:
        dest_path.parent.mkdir(parents=True, exist_ok=True)
        with self._audit_lock:
            records = sorted(self._audit_records, key=lambda r: r.agent_id)
        manifest = {
            "config_id": config_id,
            "dmft_route": dmft_route,
            "llm_model_family": self.default_model,
            "thinking_mode": self.thinking_mode,
            "reasoning_effort": self.reasoning_effort,
            "allow_locked_fallback": self.allow_locked_fallback,
            "zero_locked_fallback_used": all(not r.used_locked_fallback for r in records),
            "total_independent_agents_invoked": len(records),
            "zero_memory_sharing_enforced": all(r.isolated_context and r.shared_history_messages == 0 for r in records),
            "all_gatekeepers_passed": all(r.validator_passed for r in records),
            "total_prompt_tokens": sum(r.prompt_tokens for r in records),
            "total_completion_tokens": sum(r.completion_tokens for r in records),
            "agents": [asdict(r) for r in records],
        }
        dest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
        return manifest
