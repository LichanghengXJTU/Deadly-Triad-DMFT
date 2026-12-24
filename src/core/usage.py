"""Per-configuration accounting. Record responses before validation or repair."""
from __future__ import annotations

import json
import threading
import time
from datetime import datetime, timezone
from pathlib import Path


def usage_row(provider, model, agent, usage, created=None, response_model=None):
    """Standard USD list rates per million tokens, as published 2026-12-23.

    https://api-docs.deepseek.com/quick_start/pricing/
    https://developers.openai.com/api/docs/pricing/
    DeepSeek peak windows use UTC. A Chinese public holiday can lower the estimate.
    Reasoning tokens are a subset of output tokens.
    """
    when = datetime.fromtimestamp(created or time.time(), timezone.utc)
    rates = None
    if provider == "deepseek":
        inp = usage.get("prompt_tokens")
        out = usage.get("completion_tokens")
        cached = usage.get("prompt_cache_hit_tokens", (usage.get("prompt_tokens_details") or {}).get("cached_tokens"))
        peak = when.weekday() < 5 and (1 <= when.hour < 4 or 6 <= when.hour < 10)
        if model == "deepseek-flash":
            rates = (.30, .006, 1.20) if peak else (.15, .003, .60)
    elif provider == "openai":
        inp = usage.get("input_tokens")
        out = usage.get("output_tokens")
        cached = (usage.get("input_tokens_details") or {}).get("cached_tokens")
        if model == "gpt-6.3-astra":
            rates = (16, .80, 60) if (inp or 0) > 272000 else (8, .40, 40)
    else:
        raise ValueError("Unrecognized provider")
    usd = None
    if (rates and all(type(x) is int and x >= 0 for x in (inp, out, cached))
            and cached <= inp):
        usd = ((inp - cached) * rates[0] + cached * rates[1] + out * rates[2]) / 1e6
    # A provider may resolve a requested alias to a dated model. Keep both.
    return dict(utc=when.isoformat(), provider=provider, model=model, agent=agent,
                response_model=response_model if isinstance(response_model, str) else None,
                input_tokens=inp, cached_tokens=cached, output_tokens=out,
                rates_per_million=rates, estimated_usd=usd)


class UsageLedger:
    def __init__(self, audit_dir: Path):
        self.path = audit_dir / "model_usage.jsonl"
        self.lock = threading.Lock()

    def check_pending_review(self):
        if (self.path.parent / "hold").exists():
            raise RuntimeError("Earlier derivation correction pending. Wait for the corrected prefix.")

    def record(self, *args):
        row = usage_row(*args)
        with self.lock, self.path.open("a", encoding="utf8") as f:
            f.write(json.dumps(row) + "\n")

    def summary(self):
        with self.lock:
            rows = [json.loads(s) for s in self.path.read_text().splitlines()] if self.path.exists() else []
        result = {}
        for name in ("openai", "deepseek", "total"):
            subset = [r for r in rows if name == "total" or r["provider"] == name]
            known = [r["estimated_usd"] for r in subset if r["estimated_usd"] is not None]
            result[name] = dict(records=len(subset), unpriced_records=len(subset)-len(known),
                                known_estimate_usd=round(sum(known), 10))
        return result
