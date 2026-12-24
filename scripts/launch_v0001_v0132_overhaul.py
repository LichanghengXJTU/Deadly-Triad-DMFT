#!/usr/bin/env python3
"""Run the historical V0001–V0132 range via the staged, reviewed workflow.

The archived split-lane runner dispatched microscopic code without a complete
derivation, two kernel checks, or a review of the paired implementations.
The historical command now uses a single GPU lease for each reviewed pair.
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reviewed_command(argv: list[str]) -> list[str]:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workflow-config", type=Path, default=ROOT / "configs/workflow_config.yaml")
    parser.add_argument("--grid-config", type=Path, default=ROOT / "configs/deadly_triad_grid.yaml")
    parser.add_argument("--workflow-workers", type=int)
    parser.add_argument("--agents-per-config", type=int, default=3)
    parser.add_argument("--max-error-tolerance-pct", type=float, help=argparse.SUPPRESS)
    parser.add_argument("--transient-retries", type=int, default=2)
    parser.add_argument("--overhaul-epoch", type=float, help="Legacy resume marker for staged runs")
    args = parser.parse_args(argv)
    cmd = [
        sys.executable, "-u", str(ROOT / "src/dmft_pool_runner.py"), "--start", "V0001", "--end", "V0132",
        "--workflow-config", str(args.workflow_config), "--grid-config", str(args.grid_config),
        "--agents-per-config", str(args.agents_per_config),
        "--transient-retries", str(args.transient_retries),
        "--resume-verified-stages", "--skip-completed",
    ]
    if args.workflow_workers is not None:
        cmd.extend(["--concurrent-configs", str(args.workflow_workers)])
    return cmd


if __name__ == "__main__":
    raise SystemExit(subprocess.call(reviewed_command(sys.argv[1:]), cwd=ROOT))
