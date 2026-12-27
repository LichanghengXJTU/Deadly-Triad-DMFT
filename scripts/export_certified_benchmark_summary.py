#!/usr/bin/env python3
"""
Exports `data/v0001_v0264_certified_benchmark.csv` and `examples/README.md` from certified
configuration deliverables under `examples/V0001_* .. V0264_*`, reporting both Euclidean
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
from core.manual_review import verify_tracked
from run_workflow import _validate_comparison_metrics
from validators.result_audit import PROTOCOL, RETURN


def _verified(master: Path, heading: str) -> bool:
    log = master.parent / "verification_log.txt"
    return master.is_file() and log.is_file() and any(
        s.startswith(f"=== {heading} FORMAL VERIFICATION PASSED (") for s in log.read_text().splitlines()[-1:]
    )


def _protocol(root: Path, manifest: dict, summary: dict) -> str:
    receipt = root / "00_audit" / "manual_review.json"
    if (not receipt.exists() and manifest.get("review_status") is None
            and not manifest.get("comparison_protocol") and not summary.get("comparison_protocol")):
        return "legacy"
    if (manifest.get("comparison_protocol") != PROTOCOL or summary.get("comparison_protocol") != PROTOCOL
            or summary.get("return_protocol") != RETURN):
        raise ValueError(f"Mixed or incomplete protocols for {root.name}")
    # A reader may have just the Git checkout or also the curve archive.
    # Promotion separately requires every release asset via verify().
    verify_tracked(root)
    cid = root.name.split("_", 1)[0]
    evidence = json.loads(receipt.read_text(encoding="utf-8"))["evidence"]
    key = f"04_compute_and_curves/results/{cid}_master_compute_summary.json"
    if key not in evidence["files"] or summary.get("config_id") != cid:
        raise ValueError(f"Unbound or mismatched benchmark summary for {cid}")
    return PROTOCOL



def main() -> None:
    ap = argparse.ArgumentParser(description="Export certified V0001-V0264 benchmark CSV and examples README.")
    ap.add_argument("--examples-dir", type=Path, default=REPO_ROOT / "examples")
    ap.add_argument("--out-csv", type=Path, default=REPO_ROOT / "data" / "v0001_v0264_certified_benchmark.csv")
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
        for path in (rm_path, sum_path):
            if not path.is_file():
                raise ValueError(f"Missing benchmark input {path}")

        rm = json.loads(rm_path.read_text(encoding="utf-8"))
        ms = json.loads(sum_path.read_text(encoding="utf-8"))
        if rm["config_id"] != cid or rm.get("all_gatekeepers_passed") is not True:
            raise ValueError(f"Missing or inconsistent workflow approval for {cid}")
        _validate_comparison_metrics(cid, ms)
        protocol = _protocol(d, rm, ms)
        agg = ms["aggregate_metrics"]
        particles = sorted({r["Q_particles"] for r in ms["conditions"] if r.get("Q_particles") is not None})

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
            "lean4_verified": _verified(lean_mc, "LEAN 4"),
            "coq820_verified": _verified(coq_mc, "COQ 8.20"),
            "comparison_protocol": protocol,
            "return_protocol": ms.get("return_protocol", "legacy"),
            "manual_review": "approved" if protocol == PROTOCOL else "legacy",
            "empty_windows": agg.get("no_checkpoint_in_window"),
            "ngq_particles": ",".join(map(str, particles)) if protocol == PROTOCOL and spec.has_emphatic_trace else None,
            "micro_numerical_failures": agg.get("micro_numerical_failures"),
            "macro_numerical_failures": agg.get("macro_numerical_failures"),
            "s1_4x4_median_dyn_l2_err_pct": agg.get("env_feature_4x4_median_dyn_l2_err_pct"),
            "s1_4x4_max_c2_dyn_l2_err_pct": agg.get("env_feature_4x4_c2_max_dyn_l2_err_pct"),
            "s1_4x4_median_noise_frob_err_pct": agg.get("env_feature_4x4_median_noise_full_matrix_err_pct", agg.get("env_feature_4x4_median_noise_30kx30k_err_pct")),
            "s1_4x4_max_c2_noise_frob_err_pct": agg.get("env_feature_4x4_c2_max_noise_full_matrix_err_pct"),
            "s1_4x4_median_w_norm_err_pct": agg.get("env_feature_4x4_median_w_norm_l2_err_pct"),
            "s1_4x4_median_w_rms_err_pct": agg.get("env_feature_4x4_median_w_rms_l2_err_pct"),
            "s1_4x4_median_theta_norm_err_pct": agg.get("env_feature_4x4_median_theta_norm_l2_err_pct"),
            "s1_4x4_median_theta_rms_err_pct": agg.get("env_feature_4x4_median_theta_rms_l2_err_pct"),
            "s1_4x4_median_return_err_pct": agg.get("env_feature_4x4_median_return_l2_err_pct"),
            "global_c2_cells": agg.get("c2_satisfied_cells_count"),
            "global_c2_median_dyn_l2_err_pct": agg.get("c2_satisfied_median_dyn_l2_err_pct"),
            "global_c2_p95_dyn_l2_err_pct": agg.get("c2_satisfied_p95_dyn_l2_err_pct"),
            "global_c2_median_noise_frob_err_pct": agg.get("c2_satisfied_median_noise_full_matrix_err_pct", agg.get("c2_satisfied_median_noise_30kx30k_err_pct")),
            "global_c2_p95_noise_frob_err_pct": agg.get("c2_satisfied_p95_noise_full_matrix_err_pct"),
            "global_c2_median_theta_norm_err_pct": agg.get("c2_satisfied_median_theta_norm_l2_err_pct"),
            "global_c2_median_theta_rms_err_pct": agg.get("c2_satisfied_median_theta_rms_l2_err_pct"),
            "valid_window_max_norm_order_ratio": agg.get("global_valid_window_max_norm_order_ratio"),
            "low_dim_matched_gram_median_dyn_err_pct": agg.get("low_dim_matched_gram_median_dyn_err_pct"),
        })

    if not rows or len({r["config_id"] for r in rows}) != len(rows):
        raise ValueError("Expected unique benchmark configurations")
    rows.sort(key=lambda r: r["config_id"])
    for row in rows:
        if not row["lean4_verified"] or not row["coq820_verified"]:
            raise ValueError(f"Missing verification record for {row['config_id']}")
    args.out_csv.parent.mkdir(parents=True, exist_ok=True)
    with args.out_csv.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    md_lines = [
        "# Deadly Triad DMFT benchmarks",
        "",
        f"The table covers **{len(rows)} configurations** and 104 conditions per configuration. "
        "Every condition uses 10,000 trajectories. S1 through S6 use 10,000 features and S7 varies the feature dimension.",
        "",
        "Legacy rows preserve the original measurements. Revised rows use the full parameter mean for matched bases, "
        "joint state fields for unmatched bases and the unnormalized 1000-step return at discount 0.995. "
        "Compare errors within a single protocol. An empty window contributes no revised error.",
        "",
        "Each atlas shows the micro average and the macro prediction. The color legend identifies the first comparison cutoff. "
        "Revised reports give the window, sample count and separate accuracy measurements for every condition. "
        "See the [suite medians](../data/v0001_v0264_suite_summary.csv) and [curve archives](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/releases).",
        "",
        "| Config | Tuple `(Obj,Sol,Beh,Samp,kc,ka)` | Route | Protocol | Figures | Empty | S1 Dyn P50 (%) | S1 Noise P50 (%) | S1 Actor norm P50 (%) | S1 Actor RMS P50 (%) | S1 Target return P50 (%) | C2 Cells | C2 Dyn P50 / P95 (%) | C2 Noise P50 / P95 (%) |",
        "| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    if any("V0199" <= r["config_id"] <= "V0264" for r in rows):
        md_lines[2:2] = [
            "[Offline gallery for V0199–V0264](https://github.com/LichanghengXJTU/Deadly-Triad-DMFT/"
            "releases/download/v3.4.0-V0199-V0264/V0199-V0264-pictures.zip) (176 MiB). "
            "Extract all files and open `index.html` for the 660 original figures. "
            "The PNG links in these rows open the full-size atlas, macro/micro comparison and contrast panels.",
            "",
        ]
    dir_of = {d.name.split("_", 1)[0]: d.name for d in ex_dirs}
    for r in rows:
        tup = f"`({r['objective']},{r['critic_solver']},{r['behavior_policy']},{r['sampling']},{r['critic_multiplier']},{r['actor_multiplier']})`"
        cid = r["config_id"]
        base = f"{dir_of[cid]}/04_compute_and_curves/results/{cid}"
        atlas_rel = f"{base}_all_conditions_atlas.png"
        atlas = f"[104]({atlas_rel})" if (args.examples_dir / atlas_rel).exists() else "-"
        if "V0199" <= cid <= "V0264" and atlas != "-":
            # Skip the GitHub blob preview and its redirects for the three reviewed PNGs.
            raw = "https://raw.githubusercontent.com/LichanghengXJTU/Deadly-Triad-DMFT/refs/heads/main/examples/"
            atlas = (f"[Atlas]({raw}{atlas_rel}) · "
                     f"[Comparison]({raw}{base}_macro_vs_micro_verification.png) · "
                     f"[Contrasts]({raw}{base}_contrast_lines_panels.png)")
        kind = "legacy" if r["comparison_protocol"] == "legacy" else f"[revised]({base}_comparison.md)"
        v = {k: ("n/a" if x is None else x) for k, x in r.items()}
        c2_d = f"{v['global_c2_median_dyn_l2_err_pct']} / {v['global_c2_p95_dyn_l2_err_pct']}"
        c2_n = f"{v['global_c2_median_noise_frob_err_pct']} / {v['global_c2_p95_noise_frob_err_pct']}"
        md_lines.append(
            f"| `{cid}` | {tup} | `{r['dmft_route']}` | {kind} | {atlas} | {v['empty_windows']} | "
            f"{v['s1_4x4_median_dyn_l2_err_pct']} | {v['s1_4x4_median_noise_frob_err_pct']} | "
            f"{v['s1_4x4_median_theta_norm_err_pct']} | {v['s1_4x4_median_theta_rms_err_pct']} | "
            f"{v['s1_4x4_median_return_err_pct']} | {v['global_c2_cells']} | {c2_d} | {c2_n} |"
        )
    md_lines.append("")
    args.out_readme.write_text("\n".join(md_lines), encoding="utf-8")
    print(f"Exported {len(rows)} rows -> {args.out_csv} and {args.out_readme}")


if __name__ == "__main__":
    main()
