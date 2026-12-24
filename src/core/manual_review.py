"""Bind a per-configuration reading of the evidence to the reviewed files."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

SECTIONS = ("operator", "derivation", "formal", "implementation", "conditions",
            "figures", "conclusion")


def _read(path):
    try:
        return json.loads(path.read_text(encoding="utf8"))
    except OSError as exc:
        raise ValueError(f"Missing {path.name}") from exc


def _digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for part in iter(lambda: f.read(1024**2), b""):
            h.update(part)
    return h.hexdigest()


def evidence(root: Path) -> dict:
    audit = root / "00_audit"
    manifest = _read(audit / "workflow_run_manifest.json")
    report = _read(audit / "result_review.json")
    approval = _read(audit / "execution_approval.json")
    cid = root.name.split("_")[0]
    n = manifest.get("num_dmft_steps")
    if (n not in (10, 11) or any(r.get("config_id") != cid for r in (manifest, report, approval))
            or manifest.get("supervisor") != approval or not approval.get("digest")
            or manifest.get("review_status") != "pending_manual_review"
            or report.get("conditions") != 104):
        raise ValueError("Incomplete workflow or mismatched configuration")
    isolation = _read(audit / "agent_isolation_manifest.json")
    if not all(isolation.get(k) is True for k in
               ("all_gatekeepers_passed", "zero_locked_fallback_used", "zero_memory_sharing_enforced")):
        raise ValueError("Agent audit failed")
    results = root / "04_compute_and_curves/results"
    summary = _read(results / f"{cid}_master_compute_summary.json")
    if summary.get("review_digest") != approval["digest"]:
        raise ValueError("Results were produced by a different run")
    if len(list(results.glob(f"suite_figures/{cid}_*.png"))) != 7:
        raise ValueError("Expected seven suite figures")
    if len(list(root.glob("05_pdf_derivation/*.pdf"))) != 1:
        raise ValueError("Expected one derivation PDF")
    for suffix in ("all_conditions_atlas.png", "comparison.md", "macro_micro_averaged_curves.json.gz",
                   "grid_all_conditions_metrics.csv", "contrast_lines_panels.png"):
        if not (results / f"{cid}_{suffix}").is_file():
            raise ValueError(f"Missing {suffix}")
    for p in ("01_microscopic_equations", "02_math_and_wolfram", "03_formal_verification",
              "04_compute_and_curves", "05_pdf_derivation"):
        if not (root / p).is_dir():
            raise ValueError(f"Missing {p}")
    files = {}
    for path in sorted(root.rglob("*")):
        if any(x in path.relative_to(root).parts for x in (".lake", "__pycache__", ".olean_lib")):
            continue
        if not path.is_file() or path.name == "manual_review.json":
            continue
        key = path.relative_to(root)
        if key.parts[0] not in ("00_audit", "01_microscopic_equations", "02_math_and_wolfram",
                                "03_formal_verification", "04_compute_and_curves", "05_pdf_derivation"):
            continue
        if path.suffix in {".json", ".jsonl", ".tex", ".pdf", ".png", ".csv", ".gz", ".md",
                           ".lean", ".v", ".wls", ".py", ".txt", ".toml"} or path.name == "lean-toolchain":
            if path.is_symlink():
                raise ValueError(f"Unbound file {key}")
            files[str(key)] = _digest(path)
    return dict(config_id=cid, files=files, cells=_coverage(report))


def _coverage(report):
    cells = sorted({row["cell_id"] for row in report["condition_records"]})
    if len(cells) != 104 or len(report["condition_records"]) != 104:
        raise ValueError("Incomplete per-condition data")
    return cells


def verify(root: Path) -> dict:
    """Require a signed review of the configuration and its complete results."""
    receipt = _read(root / "00_audit/manual_review.json")
    expected = evidence(root)
    if (receipt.get("approved") is not True or receipt.get("evidence") != expected
            or not str(receipt.get("reviewer", "")).strip()):
        raise ValueError("Manual approval is absent or stale")
    check_notes(receipt, expected)
    return receipt


def check_notes(receipt, expected):
    notes = receipt.get("notes", {})
    if (len(set(expected["cells"])) != 104 or
            not all(isinstance(notes.get(key), str) and notes[key].strip() for key in SECTIONS)):
        raise ValueError("Incomplete review of configuration, figures or recorded conditions")


def _submissions(files):
    return {key for key in files if re.fullmatch(r"00_audit/supervisor_attempt_[0-9]{2}\.json", key)}


def _public_record(record):
    # Keep the actual review and model settings. Never copy service retrieval handles.
    return {key: record[key] for key in
            ("digest", "model", "effort", "mode", "review", "terminal", "source_sha256") if key in record}


def public_review(root: Path, receipt: dict) -> dict:
    """Add a public view to the receipt, preserving the hashes of private originals."""
    files = receipt["evidence"]["files"]
    history = {}
    for key in sorted(_submissions(files)):
        if _digest(root / key) != files[key]:
            raise ValueError("Changed submission record")
        history[key] = _public_record(_read(root / key))
    return {**receipt, "public_submissions": history}


def _check_submissions(root, files, receipt):
    # Staging has every original. A source checkout has the public projection.
    if "public_submissions" not in receipt:
        return set()
    history = receipt["public_submissions"]
    if not isinstance(history, dict) or set(history) != _submissions(files):
        raise ValueError("Incomplete public review history")
    for key, row in history.items():
        path = root / key
        if (not isinstance(row, dict) or not row.get("digest") or row != _public_record(row)
                or (path.is_file() and row != _public_record(_read(path)))):
            raise ValueError("Invalid public review record")
    return set(history)


def verify_tracked(root: Path) -> None:
    """A checkout may lack release assets and private submissions. Promotion also requires verify()."""
    receipt = _read(root / "00_audit/manual_review.json")
    expected = receipt["evidence"]
    if receipt.get("approved") is not True or not str(receipt.get("reviewer", "")).strip():
        raise ValueError("No approval")
    cid = root.name.split("_")[0]
    files = expected["files"]
    prefix = "04_compute_and_curves/results/"
    archive = prefix + cid + "_macro_micro_averaged_curves.json.gz"
    png = {p for p in files if p.startswith(prefix + "suite_figures/" + cid + "_") and p.endswith(".png")}
    if len(png) != 7 or archive not in files or expected["config_id"] != cid:
        raise ValueError("Review does not cover the release assets")
    local_only = _check_submissions(root, files, receipt)
    for path, checksum in files.items():
        p = root / path
        if Path(path).is_absolute() or ".." in Path(path).parts or p.is_symlink():
            raise ValueError("Unsafe path in review")
        if not p.exists() and path in png | {archive} | local_only:
            continue
        if not p.is_file() or _digest(p) != checksum:
            raise ValueError(f"Missing or modified reviewed file {path}")
    check_notes(receipt, expected)
    for k in ("workflow_run_manifest.json", "execution_approval.json", "result_review.json",
              "agent_isolation_manifest.json", "proof_correspondence.json"):
        if "00_audit/" + k not in files:
            raise ValueError(f"Missing reviewed audit file {k}")
    report = _read(root / "00_audit/result_review.json")
    if expected["cells"] != _coverage(report) or report.get("conditions") != 104:
        raise ValueError("Inconsistent review coverage")
