"""Verify the complete V0199 to V0264 revision before changing any published example."""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from contextlib import ExitStack
from pathlib import Path

import yaml

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))
from core.config_catalog import ConfigCatalog
from core.manual_review import public_review, verify, verify_tracked
from core.supervisor import supervise
from core.usage import UsageLedger
from validators.result_audit import audit_results, render_comparison_report


def read(path):
    return json.loads(path.read_text())


def certify(root, spec, grid):
    """Offline replay of the exact material reviewed before and after computation."""
    cid = spec.config_id
    audit = root / "00_audit"
    if (audit / "hold").exists():
        raise ValueError(f"Pending correction in {cid}")
    receipt = verify(root)
    verify_tracked(root)
    approval = read(audit / "execution_approval.json")
    manifest = read(audit / "workflow_run_manifest.json")
    if manifest["estimated_model_cost"] != UsageLedger(audit).summary():
        raise ValueError(f"Inconsistent cost records for {cid}")
    runner = root / "04_compute_and_curves/remote_grid_runner.py"
    # Replay the same checks as the GPU gate, including historical receipts,
    # recorded decisions, proof correspondence and the exact bytes of every input.
    cfg = {"model": "gpt-6.3-astra", "reasoning_effort": "max"}
    if supervise(spec, root, grid, runner, cfg, UsageLedger(audit), resume_only=True) != approval:
        raise ValueError(f"Stale review for {cid}")
    compute = root / "04_compute_and_curves"
    results = compute / "results"
    summary = read(results / f"{cid}_master_compute_summary.json")
    for k, label in (("micro_mc_impl.py", "micro_code"), ("macro_dmft_impl.py", "macro_code"),
                     ("remote_grid_runner.py", "runner"), ("deadly_triad_grid.json", "grid")):
        if not (hashlib.sha256((compute / k).read_bytes()).hexdigest()
                == summary[label + "_sha256"] == approval["sha256"][k]):
            raise ValueError(f"{cid} changed {label} after approval")
    report = audit_results(cid, results, grid)
    if report != read(audit / "result_review.json") or render_comparison_report(summary, report) != (
            results / f"{cid}_comparison.md").read_text():
        raise ValueError(f"Result review or conclusions changed in {cid}")
    return receipt


def swap(pairs, archive):
    """Keep the previous directories on the same volume and restore on any exception."""
    archive.mkdir()
    replaced = []
    try:
        for candidate, dest in pairs:
            old = archive / dest.name
            dest.rename(old)
            replaced.append((candidate, dest, old))
            candidate.rename(dest)
    except BaseException:
        for candidate, dest, old in reversed(replaced):
            if dest.exists():
                dest.rename(candidate)
            old.rename(dest)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("staging", type=Path)
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    base = args.staging.resolve(strict=True)
    catalog = ConfigCatalog(REPO / "data/linear_v_1584_configurations.tsv")
    grid = yaml.safe_load((REPO / "configs/deadly_triad_grid.yaml").read_text())
    if base.is_relative_to(REPO / "examples") or base == REPO:
        parser.error("Use an independent staging directory")
    original = REPO / "examples"
    if subprocess.check_output(["git", "status", "--porcelain", "--", "examples"], cwd=REPO):
        parser.error("Uncommitted example changes require reconciliation first")
    with ExitStack() as stack:
        work = Path(stack.enter_context(tempfile.TemporaryDirectory(dir=base)))
        pairs = []
        for i in range(199, 265):
            spec = catalog.get(f"V{i:04d}")
            root = base / spec.config_id
            dest = spec.default_output_dir(REPO)
            if root.is_symlink() or dest.is_symlink() or not dest.is_dir() or dest.parent != original:
                raise ValueError("Unexpected example path")
            lock = stack.enter_context((root / "00_audit/.workflow.lock").open("a+"))
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            receipt = certify(root, spec, grid)
            candidate = work / dest.name
            for key in [*receipt["evidence"]["files"], "00_audit/manual_review.json"]:
                src = root / key
                if not src.resolve(strict=True).is_relative_to(root) or src.is_symlink():
                    raise ValueError(f"Unexpected path {key}")
                target = candidate / key
                target.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(src, target)
            public = public_review(candidate, receipt)
            (candidate / "00_audit/manual_review.json").write_text(
                json.dumps(public, indent=2, ensure_ascii=False, allow_nan=False), encoding="utf-8")
            verify(candidate)
            verify_tracked(candidate)
            pairs.append((candidate, dest))
        if args.apply:
            swap(pairs, base / "previous_examples")
        print(f"Verified {len(pairs)} configurations. Applied = {args.apply}")


if __name__ == "__main__":
    main()
