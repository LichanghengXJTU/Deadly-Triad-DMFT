#!/usr/bin/env python3
"""
Exports `data/v0001_v0198_certified_benchmark.csv` and `examples/README.md` from certified
configuration deliverables under `examples/V0001_* .. V0198_*`, reporting both Euclidean
norms (`w_norm`, `theta_norm`) and RMS norms (`w_rms`, `theta_rms`) as well as P50, P95,
Suite-1 Max, and valid-window norm-order ratio metrics.
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from core.config_catalog import ConfigCatalog


def main() -> None:
    ap = argparse.ArgumentParser(description="Export certified V0001-V0198 benchmark CSV and examples README.")
    ap.add_argument("--examples-dir", type=Path, default=REPO_ROOT / "examples")
    ap.add_argument("--out-csv", type=Path, default=REPO_ROOT / "data" / "v0001_v0198_certified_benchmark.csv")
    ap.add_argument("--out-readme", type=Path, default=REPO_ROOT / "examples" / "README.md")
    args = ap.parse_args()

    catalog = ConfigCatalog(REPO_ROOT / "data" / "linear_v_1584_configurations.tsv")
    ex_dirs = sorted(args.examples_dir.glob("V0*_*"))
    if not ex_dirs:
        raise SystemExit(f"No V0*_* configuration directories found in {args.examples_dir}")

    rows: List[Dict[str, Any]] = []
    for d in ex_dirs:
        cid = d.name.split("_", 1)[0]
        spec = catalog.get(cid)
        rm_path = d / "00_audit" / "workflow_run_manifest.json"
        sum_path = d / "04_compute_and_curves" / "results" / f"{cid}_master_compute_summary.json"
        lean_mc = d / "03_formal_verification" / "lean4" / f"MasterChain_{cid}_DMFT.lean"
        coq_mc = d / "03_formal_verification" / "coq" / f"MasterChain_{cid}_DMFT.v"
        if not (rm_path.exists() and sum_path.exists()):
            continue

        rm = json.loads(rm_path.read_text(encoding="utf-8"))
        ms = json.loads(sum_path.read_text(encoding="utf-8"))
        agg = ms.get("aggregate_metrics") or {}

        rows.append({
            "config_id": cid,
            "objective": spec.objective,
            "critic_solver": spec.solver,
            "behavior_policy": spec.behavior,
            "sampling": spec.sampling,
            "critic_multiplier": spec.kc,
            "actor_multiplier": spec.ka,
            "dmft_route": spec.dmft_route,
            "num_dmft_steps": spec.num_dmft_steps,
            "all_gatekeepers_passed": bool(rm.get("all_gatekeepers_passed")),
            "lean4_verified": lean_mc.exists(),
            "coq820_verified": coq_mc.exists(),
            "s1_4x4_median_dyn_l2_err_pct": agg.get("env_feature_4x4_median_dyn_l2_err_pct"),
            "s1_4x4_max_c2_dyn_l2_err_pct": agg.get("env_feature_4x4_c2_max_dyn_l2_err_pct"),
            "s1_4x4_median_noise_frob_err_pct": agg.get("env_feature_4x4_median_noise_30kx30k_err_pct"),
            "s1_4x4_max_c2_noise_frob_err_pct": agg.get("env_feature_4x4_c2_max_noise_full_matrix_err_pct"),
            "s1_4x4_median_w_norm_err_pct": agg.get("env_feature_4x4_median_w_norm_l2_err_pct"),
            "s1_4x4_median_w_rms_err_pct": agg.get("env_feature_4x4_median_w_rms_l2_err_pct"),
            "s1_4x4_median_theta_norm_err_pct": agg.get("env_feature_4x4_median_theta_norm_l2_err_pct"),
            "s1_4x4_median_theta_rms_err_pct": agg.get("env_feature_4x4_median_theta_rms_l2_err_pct"),
            "s1_4x4_median_return_err_pct": agg.get("env_feature_4x4_median_return_l2_err_pct"),
            "global_c2_cells": agg.get("c2_satisfied_cells_count"),
            "global_c2_median_dyn_l2_err_pct": agg.get("c2_satisfied_median_dyn_l2_err_pct"),
            "global_c2_p95_dyn_l2_err_pct": agg.get("c2_satisfied_p95_dyn_l2_err_pct"),
            "global_c2_median_noise_frob_err_pct": agg.get("c2_satisfied_median_noise_30kx30k_err_pct"),
            "global_c2_p95_noise_frob_err_pct": agg.get("c2_satisfied_p95_noise_full_matrix_err_pct"),
            "global_c2_median_theta_norm_err_pct": agg.get("c2_satisfied_median_theta_norm_l2_err_pct"),
            "global_c2_median_theta_rms_err_pct": agg.get("c2_satisfied_median_theta_rms_l2_err_pct"),
            "valid_window_max_norm_order_ratio": agg.get("global_valid_window_max_norm_order_ratio"),
            "low_dim_matched_gram_median_dyn_err_pct": agg.get("low_dim_matched_gram_median_dyn_err_pct"),
        })

    rows.sort(key=lambda r: r["config_id"])
    args.out_csv.parent.mkdir(parents=True, exist_ok=True)
    with args.out_csv.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    md_lines = [
        "# Certified Deadly Triad DMFT Showcase Configurations (`V0001`--`V0198`)",
        "",
        f"Total certified configurations exported: **{len(rows)}** (104 conditions each, $N = 10{{,}}000 \\times R = 10{{,}}000$ FP64).",
        "",
        "Each row links the configuration's 104-condition atlas (`*_all_conditions_atlas.png`: one panel per condition with seven observables, "
        "solid = 10k-trajectory Micro MC, dashed = Macro DMFT, gray = beyond the quenched Cramer horizon, pink = beyond the Gaussian second-moment pole). "
        "The [GitHub Releases](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases) include the curve archives. "
        "Per-suite error medians over all 104 conditions are in "
        "[`data/v0001_v0198_suite_summary.csv`](../data/v0001_v0198_suite_summary.csv).",
        "",
        "| Config | Tuple `(Obj,Sol,Beh,Samp,kc,ka)` | Route | Atlas | S1 Dyn P50 (%) | S1 Noise P50 (%) | S1 `theta_norm` (%) | S1 `theta_rms` (%) | C2 Cells | C2 Dyn P50 / P95 (%) | C2 Noise P50 / P95 (%) |",
        "| :--- | :--- | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    dir_of = {d.name.split("_", 1)[0]: d.name for d in ex_dirs}
    for r in rows:
        tup = f"`({r['objective']},{r['critic_solver']},{r['behavior_policy']},{r['sampling']},{r['critic_multiplier']},{r['actor_multiplier']})`"
        c2_d = f"{r['global_c2_median_dyn_l2_err_pct']} / {r['global_c2_p95_dyn_l2_err_pct']}"
        c2_n = f"{r['global_c2_median_noise_frob_err_pct']} / {r['global_c2_p95_noise_frob_err_pct']}"
        cid = r["config_id"]
        atlas_rel = f"{dir_of[cid]}/04_compute_and_curves/results/{cid}_all_conditions_atlas.png"
        atlas = f"[104]({atlas_rel})" if (args.examples_dir / atlas_rel).exists() else "-"
        md_lines.append(
            f"| `{cid}` | {tup} | `{r['dmft_route']}` | {atlas} | {r['s1_4x4_median_dyn_l2_err_pct']} | "
            f"{r['s1_4x4_median_noise_frob_err_pct']} | {r['s1_4x4_median_theta_norm_err_pct']} | "
            f"{r['s1_4x4_median_theta_rms_err_pct']} | {r['global_c2_cells']} | {c2_d} | {c2_n} |"
        )
    md_lines.append("")
    args.out_readme.write_text("\n".join(md_lines), encoding="utf-8")
    print(f"Exported {len(rows)} rows -> {args.out_csv} and {args.out_readme}")


if __name__ == "__main__":
    main()
