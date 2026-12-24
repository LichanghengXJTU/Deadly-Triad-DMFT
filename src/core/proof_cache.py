"""Accept individual candidate proofs only for the exact prefix they were given."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path


def prefixes(root: Path, cid: str, steps: int):
    prefix = hashlib.sha256()
    for ext in ("tex", "json"):
        path = root / "01_microscopic_equations" / f"{cid}_microscopic_equations.{ext}"
        prefix.update(hashlib.sha256(path.read_bytes()).digest())
    for i in range(1, steps+1):
        for ext in ("verified.json", "conclusion.tex", "derivation.wls"):
            path = root / "02_math_and_wolfram" / f"Step{i:02d}_{ext}"
            prefix.update(hashlib.sha256(path.read_bytes()).digest())
        yield i, prefix.hexdigest()


def candidates(root, cid, steps):
    cache = root.parent / "proofs" / cid
    if not cache.is_dir():
        return
    for i, sig in prefixes(root, cid, steps):
        for lang, suffix in (("lean4", "lean"), ("coq", "v")):
            folder = cache / sig / lang
            record = folder / "proof.json"
            if not record.is_file():
                continue
            item = json.loads(record.read_text())
            src = folder / f"Step{i:02d}.{suffix}"
            if ((item["config_id"], item["step"], item["language"], item["source_sha256"])
                    != (cid, i, lang, sig) or item["filename"] != src.name):
                raise ValueError("Wrong configuration, language or source prefix in proof cache")
            code = src.read_bytes()
            if hashlib.sha256(code).hexdigest() != item["proof_sha256"]:
                raise ValueError("Candidate proof changed after compilation")
            yield lang, src.name, code, item


def stage_candidates(root, spec):
    """Only supply drafts to the normal semantic and compilation checks, including MasterChain."""
    records = []
    for lang, name, code, item in candidates(root, spec.config_id, spec.num_dmft_steps):
        path = root / "03_formal_verification" / lang / name
        if path.exists():
            continue
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("xb") as f:
            f.write(code)
        records.append(item)
    if records:
        audit = root / "00_audit/prefix_proofs.json"
        existing = json.loads(audit.read_text()) if audit.exists() else []
        audit.write_text(json.dumps(existing + records, indent=2))
    return len(records)
