"""Watch a staged range, resume completed drafts under the workflow lock and report costs.

This controller has no publishing or automatic supervisor-retry capability.
"""
from __future__ import annotations

import argparse
import csv
import fcntl
import json
import os
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / 'src'))
from core.config_catalog import ConfigCatalog
from core.usage import UsageLedger
from dmft_pool_runner import _resume_args
import yaml


def resume_flags(base, spec, grid):
    """Reuse a checked solver pair or completed grid on an interrupted run."""
    root = base / spec.config_id
    args = _resume_args(root, spec, grid, resume_drafts=False)
    if args:
        return args
    return ['--from-stage', '3' if (base / 'review_prefixes').is_file() else '2']


def busy(audit):
    path = audit / '.workflow.lock'
    if not path.exists():
        return False
    with path.open() as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return True
        return False


def inspect_run(base, spec):
    cid = spec.config_id
    root = base / cid
    audit = root / '00_audit'
    log = base / 'logs' / (cid + '.full.rc')
    steps = sum((root / '02_math_and_wolfram' / f'Step{i:02d}_verified.json').is_file()
                for i in range(1, spec.num_dmft_steps + 1))
    active = busy(audit)
    ready = steps == spec.num_dmft_steps
    manifest = audit / 'workflow_run_manifest.json'
    if (audit / "hold").exists():
        state = 'hold'
    elif active:
        state = 'in_progress'
    elif manifest.is_file() and json.loads(manifest.read_text()).get('supervisor'):
        state = json.loads(manifest.read_text())['review_status']
    elif log.is_file():
        state = 'inspect_failure'
    elif ready:
        state = 'ready_for_recheck'
        if (base / 'review_prefixes').is_file():
            from core.proof_cache import prefixes
            digest = list(prefixes(root, cid, steps))[-1][1]
            seal = base / 'reviewed' / (cid + '.sha256')
            if not seal.is_file() or seal.read_text().strip() != digest:
                state = 'derivation_review'
    elif audit.exists():
        state = 'draft_incomplete'
    else:
        state = 'not_started'
    counts = UsageLedger(audit).summary()
    row = dict(config=cid, status=state,
               micro=int((root / '01_microscopic_equations' / (cid + '_microscopic_equations.json')).exists()),
               steps=steps, expected_steps=spec.num_dmft_steps,
               lean=len(list((root / '03_formal_verification/lean4/ActiveProof').glob('Step*.lean'))),
               coq=len(list((root / '03_formal_verification/coq').glob('Step*.v'))),
               review_requests=len(list(audit.glob('supervisor_attempt_*.json'))),
               result_audit=int((audit / 'result_review.json').exists()))
    from core.proof_cache import candidates
    if (base / "proofs" / cid).is_dir():
        try:
            parts = list(candidates(root, cid, steps))
        except FileNotFoundError:
            parts = []
        for key, lang in (("lean", "lean4"), ("coq", "coq")):
            row[key + "_individual_drafts"] = sum(p[0] == lang for p in parts)
    else:
        row.update(lean_individual_drafts=0, coq_individual_drafts=0)
    for provider in ('deepseek', 'openai', 'total'):
        r = counts[provider]
        row[provider + '_responses'] = r['records']
        row[provider + '_estimated_usd'] = f"{r['known_estimate_usd']:.9f}"
        row[provider + '_unpriced'] = r['unpriced_records']
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('staging', type=Path)
    parser.add_argument('--start', type=int, default=199)
    parser.add_argument('--end', type=int, default=264)
    parser.add_argument('--workers', type=int, default=16)
    parser.add_argument('--agents', type=int, default=3)
    parser.add_argument('--dispatch', action='store_true', help='Recheck idle drafts and regenerate from the first failed step before formal verification')
    parser.add_argument('--watch', action='store_true')
    args = parser.parse_args()
    base = args.staging.resolve(strict=True)
    if base == REPO or base.is_relative_to(REPO / 'examples') or base.is_relative_to(REPO / 'data'):
        parser.error('Use a staging directory outside archived examples and data')
    if not 1 <= args.start <= args.end <= 1584 or min(args.workers, args.agents) < 1:
        parser.error('Invalid range or concurrency')
    logs = base / 'logs'
    logs.mkdir(exist_ok=True)
    catalog = ConfigCatalog(REPO / 'data/linear_v_1584_configurations.tsv')
    specs = [catalog.get(str(i)) for i in range(args.start, args.end+1)]
    active = {}
    grid = yaml.safe_load((REPO / 'configs/deadly_triad_grid.yaml').read_text())
    by_id = {spec.config_id: spec for spec in specs}
    if args.dispatch:
        lock = (base / '.dispatch.lock').open('a+')
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    while True:
        for cid, proc in list(active.items()):
            rc = proc.poll()
            if rc is not None:
                if rc != 2:
                    (logs / (cid + '.full.rc')).write_text(str(rc))
                print(time.ctime(), cid, 'completed with exit code', rc, flush=True)
                del active[cid]
        try:
            rows = [inspect_run(base, spec) for spec in specs]
        except json.JSONDecodeError:
            if not args.watch:
                raise
            time.sleep(1)
            continue
        tmp = base / f'.costs.{os.getpid()}'
        with tmp.open('w', newline='') as f:
            writer = csv.DictWriter(f, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
        tmp.replace(base / 'progress_costs.csv')
        if (base / 'stop_dispatch').is_file() and not active:
            return
        if args.dispatch and not (base / 'pause').exists():
            for row in rows:
                if len(active) >= args.workers:
                    break
                cid = row['config']
                if row['status'] != 'ready_for_recheck' or cid in active:
                    continue
                try:
                    flags = resume_flags(base, by_id[cid], grid)
                except (ValueError, OSError, KeyError, TypeError) as exc:
                    (logs / (cid + '.full.rc')).write_text('1')
                    print(time.ctime(), cid, 'requires inspection', type(exc).__name__, flush=True)
                    continue
                cmd = [sys.executable, '-u', 'src/run_workflow.py', cid, *flags,
                       '--output-dir', str(base / cid), '--max-parallel-agents', str(args.agents), '--no-color']
                with (logs / (cid + '.full.log')).open('a') as log:
                    active[cid] = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, cwd=REPO)
                print(time.ctime(), cid, 'started', active[cid].pid, flush=True)
        if not args.watch and not active:
            break
        if not active and all(r['status'] == 'pending_manual_review' for r in rows):
            break
        time.sleep(15)


if __name__ == '__main__':
    main()
