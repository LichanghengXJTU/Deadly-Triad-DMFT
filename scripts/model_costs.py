"""Report per-configuration usage and batch totals separately, using response receipts."""
from __future__ import annotations

import argparse
import csv
import json
import os
from pathlib import Path
import re
import statistics
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from core.usage import UsageLedger


def model_costs(root):
    cid = root.name.split("_")[0]
    audit = root / "00_audit"
    cost = UsageLedger(audit).summary()
    row = {"config": cid}
    for name in ("deepseek", "openai"):
        item = cost[name]
        row[name + "_estimated_usd"] = round(item["known_estimate_usd"], 8)
        row[name + "_priced_receipts"] = item["records"] - item["unpriced_records"]
        row[name + "_unpriced"] = item["unpriced_records"]
    attempts = [json.loads(p.read_text()) for p in sorted(audit.glob("supervisor_attempt_*.json"))]
    if (audit / "manual_review.json").is_file():
        receipt = json.loads((audit / "manual_review.json").read_text())
        if "public_submissions" in receipt:
            attempts = list(receipt["public_submissions"].values())
    row["openai_attempts"] = len(attempts)
    row["joint_attempts"] = sum(a.get("mode") == "independent_slices" for a in attempts)
    row["earlier_attempts"] = len(attempts) - row["joint_attempts"]
    row["estimate_usd"] = round(cost["total"]["known_estimate_usd"], 8)
    row["unpriced"] = cost["total"]["unpriced_records"]
    row["stage_complete"] = (audit / "workflow_run_manifest.json").exists()
    row["manual_receipt"] = (audit / "manual_review.json").exists()
    return row


def submission_summary(rows):
    """Compare genuinely single-pass runs separately from the earlier revision campaign."""
    earlier = sum(r["earlier_attempts"] for r in rows)
    joint = sum(r["joint_attempts"] for r in rows)
    counts = (f"The earlier workflow submitted {earlier} OpenAI requests. "
              f"The one-pass workflow submitted {joint}.")
    single = [r for r in rows if r["joint_attempts"] == 1 and r["earlier_attempts"] == 0
              and r["openai_priced_receipts"] == 1 and r["openai_unpriced"] == 0]
    if not single:
        return counts
    astra = statistics.mean(r["openai_estimated_usd"] for r in single)
    ds = statistics.mean(r["deepseek_estimated_usd"] for r in single)
    missing = sum(r["deepseek_unpriced"] for r in single)
    return (f"{counts} For the {len(single)} configurations with one priced one-pass "
            f"review and no earlier submission, the average to date is USD {astra + ds:.4f} "
            f"per configuration (Astra {astra:.4f}, DeepSeek {ds:.4f}). "
            f"This excludes {missing} unpriced DeepSeek requests in this group.")


def report(staging, output=None):
    output = output or staging
    roots = sorted(p for p in staging.glob("V*") if p.is_dir() and
                   re.fullmatch(r"V\d{4}(?:_(?:Gaussian_DMFT|NonGaussian_NGQ_DMFT))?", p.name)
                   and ("_" not in p.name or (p / "00_audit/model_usage.jsonl").is_file()))
    rows = [model_costs(root) for root in roots]
    if not rows:
        raise ValueError("No configuration directories")
    if len(set(r["config"] for r in rows)) != len(rows):
        raise ValueError("Duplicate configuration ledger")
    costs = [r["estimate_usd"] for r in rows]
    total = sum(costs)
    lines = [
        "# Model cost by configuration", "",
        f"Each configuration averages **USD {statistics.mean(costs):.4f}** to date. "
        f"The median is USD {statistics.median(costs):.4f}. "
        f"The range is USD {min(costs):.4f} to {max(costs):.4f}.", "",
        f"The **batch total across {len(rows)} configurations** is USD {total:.4f}. "
        f"DeepSeek accounts for USD {sum(r['deepseek_estimated_usd'] for r in rows):.4f} "
        f"and OpenAI accounts for USD {sum(r['openai_estimated_usd'] for r in rows):.4f}.", "",
        f"These figures estimate model charges from returned tokens. They exclude "
        f"{sum(r['unpriced'] for r in rows)} requests without priced receipts, "
        "requests in flight, future work and server rental. A dash indicates no priced response. "
        "The provider invoice determines the final charge.", "",
        submission_summary(rows), "",
        "Earlier and one-pass columns count OpenAI submissions under the two workflows. "
        "Retrieving a submitted review adds no submission.", "",
        "| Configuration | DeepSeek USD | OpenAI USD | Earlier | One-pass | Combined USD | Unpriced requests |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for r in rows:
        values = [f"{r[k + '_estimated_usd']:.5f}" if r[k + '_priced_receipts'] else "-"
                  for k in ("deepseek", "openai")]
        summed = f"{r['estimate_usd']:.5f}" if values != ["-", "-"] else "-"
        lines.append(f"| {r['config']} | {values[0]} | {values[1]} | {r['earlier_attempts']} | "
                     f"{r['joint_attempts']} | {summed} | {r['unpriced']} |")
    output.mkdir(parents=True, exist_ok=True)
    path = output / f".cost-{os.getpid()}"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    path.replace(output / "model_costs.md")
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    path.replace(output / "model_costs.csv")
    return lines[2:9:2]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("staging", type=Path)
    parser.add_argument("--output", type=Path, help="Directory for Markdown and CSV reports")
    parser.add_argument("--watch", action="store_true")
    args = parser.parse_args()
    while True:
        try:
            summary = report(args.staging, args.output)
        except json.JSONDecodeError:
            if not args.watch:
                raise
        else:
            if not args.watch:
                print("\n".join(summary))
                break
        if (args.staging / "stop_cost_report").exists():
            break
        time.sleep(30)
