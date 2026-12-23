#!/usr/bin/env python3
"""
Aggregate every certified experimental condition (264 configurations x 104 conditions) into the
statistics reported in the top-level README.

Reads   examples/<Vxxxx>_*/04_compute_and_curves/results/<Vxxxx>_macro_micro_averaged_curves.json.gz
Writes  data/v0001_v0264_suite_summary.csv   (one row per configuration x suite)
Prints  the README tables: valid-window accuracy by route and by suite, and the
        predictability-horizon comparison (t <= T_max versus t > T_max).

Definitions
- Valid window: t <= T_max, where T_max is reported by the macro solver. Two kinds are distinguished:
    horizon : finite-ensemble quenched Cramer horizon T_max(R) = ln R / I(v_2) of a supercritical
              emphatic trace (C^2 lost at the origin);
    pole    : Gaussian second-moment pole of the behavior importance weight (dynamic crossing of
              v_crit, or innate pole sigma_pi^2 >= 2 sigma_mu^2 with T_max = 0).
  Conditions without T_max use the full horizon T = 1000. Conditions with T_max = 0 have no valid
  window and are reported separately.
- Half-split discrepancy: 0.5 * ||Cov_A - Cov_B||_F / ||Cov_full||_F, where Cov_A and Cov_B are the
  empirical noise covariances of two disjoint halves (5,000 + 5,000) of the 10,000 microscopic
  trajectories. By the triangle inequality it approximates a lower bound on the relative error that
  any deterministic prediction must incur against at least one of the two halves.
"""
from __future__ import annotations

import csv
import gzip
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Optional

REPO_ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = REPO_ROOT / "examples"
OUT_CSV = REPO_ROOT / "data" / "v0001_v0264_suite_summary.csv"
SUITES = ["S1", "S2", "S3", "S4", "S5", "S6", "S7"]


def _num(v: Any) -> Optional[float]:
    if isinstance(v, (int, float)) and math.isfinite(float(v)):
        return float(v)
    return None


def _q(vals: List[Optional[float]], p: float) -> float:
    xs = sorted(x for x in vals if x is not None)
    if not xs:
        return float("nan")
    k = (len(xs) - 1) * p
    lo, hi = math.floor(k), math.ceil(k)
    return xs[lo] + (xs[hi] - xs[lo]) * (k - lo)


def _share(vals: List[Optional[float]], thr: float) -> float:
    xs = [x for x in vals if x is not None]
    return 100.0 * sum(1 for x in xs if x <= thr) / len(xs) if xs else float("nan")


def _median_in_window(curve: List[Dict[str, Any]], key: str, lo: float, hi: float) -> Optional[float]:
    xs = []
    for p in curve:
        t, v = _num(p.get("t")), _num(p.get(key))
        if t is not None and v is not None and lo < t <= hi:
            xs.append(v)
    return _q(xs, 0.5) if xs else None


def collect() -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    for d in sorted(p for p in EXAMPLES.glob("V0*_*") if p.is_dir()):
        cid = d.name.split("_", 1)[0]
        gz = d / "04_compute_and_curves" / "results" / f"{cid}_macro_micro_averaged_curves.json.gz"
        if not gz.exists():
            continue
        with gzip.open(gz, "rt", encoding="utf-8") as fh:
            payload = json.load(fh)
        route = "NGQ_11_STEP" if "NonGaussian" in d.name else "GAUSSIAN_10_STEP"
        manifest = d / "00_audit" / "workflow_run_manifest.json"
        behavior = json.loads(manifest.read_text(encoding="utf-8"))["config_spec"]["behavior"]
        for entry in payload.values():
            m = entry["meta"]
            mic = entry.get("micro_averaged_curve") or []
            t_max = _num(m.get("theoretical_T_max"))
            shaded = t_max is not None and t_max < 1000.0
            kind = None
            if shaded:
                kind = "horizon" if (not m.get("innate_gauss_pole") and m.get("c2_satisfied_at_origin") is False) else "pole"
            r = {
                "config_id": cid, "route": route, "behavior": behavior, "cell_id": m["cell_id"],
                "suite": str(m["suite_id"])[:2], "t_max": t_max, "shaded": shaded, "kind": kind,
                "no_window": shaded and t_max == 0.0,
                "dyn": _num(m.get("pre_Tmax_dyn_l2_err_pct")),
                "noise": _num(m.get("pre_Tmax_noise_frob_err_pct")),
                "ret": _num(m.get("return_pi_curve_l2_err_pct")),
                "full_noise": _num(m.get("full_T1000_noise_frob_err_pct")),
                "split_left": None, "split_right": None, "split_right_peak": None, "split_all": None,
            }
            if shaded:
                r["split_left"] = _median_in_window(mic, "half_split_cov_discrepancy_pct", 0.0, t_max) if t_max > 0 else None
                r["split_right"] = _median_in_window(mic, "half_split_cov_discrepancy_pct", t_max, 1e12)
                peak = [_num(p.get("half_split_cov_discrepancy_pct")) for p in mic
                        if _num(p.get("t")) is not None and p["t"] > t_max]
                peak = [x for x in peak if x is not None]
                r["split_right_peak"] = max(peak) if peak else None
            else:
                r["split_all"] = _median_in_window(mic, "half_split_cov_discrepancy_pct", 0.0, 1e12)
            rows.append(r)
    return rows


def write_suite_csv(rows: List[Dict[str, Any]]) -> None:
    OUT_CSV.parent.mkdir(parents=True, exist_ok=True)
    keys = sorted({(r["config_id"], r["suite"]) for r in rows})
    with OUT_CSV.open("w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["config_id", "route", "behavior", "suite", "conditions", "conditions_quenched_horizon",
                    "conditions_gaussian_pole",
                    "median_dyn_l2_err_pct", "median_noise_frob_err_pct", "median_return_l2_err_pct",
                    "max_dyn_l2_err_pct", "max_noise_frob_err_pct"])
        for cid, s in keys:
            sub = [r for r in rows if r["config_id"] == cid and r["suite"] == s]
            val = [r for r in sub if not r["no_window"]]
            dyn = [r["dyn"] for r in val]
            noi = [r["noise"] for r in val]
            ret = [r["ret"] for r in val]
            fmt = lambda x: "" if (x is None or (isinstance(x, float) and math.isnan(x))) else f"{x:.4f}"
            w.writerow([cid, sub[0]["route"], sub[0]["behavior"], s, len(sub),
                        sum(r["kind"] == "horizon" for r in sub), sum(r["kind"] == "pole" for r in sub),
                        fmt(_q(dyn, 0.5)), fmt(_q(noi, 0.5)), fmt(_q(ret, 0.5)),
                        fmt(max([x for x in dyn if x is not None], default=None)),
                        fmt(max([x for x in noi if x is not None], default=None))])


def report(rows: List[Dict[str, Any]]) -> None:
    val = [r for r in rows if not r["no_window"]]
    print(f"Configurations: {len({r['config_id'] for r in rows})} | conditions: {len(rows)} | "
          f"with a valid window: {len(val)} | T_max = 0: {sum(r['no_window'] for r in rows)} | "
          f"quenched horizon: {sum(r['kind'] == 'horizon' for r in rows)} | Gaussian pole: {sum(r['kind'] == 'pole' for r in rows)}")
    print("\nValid-window accuracy by route (median | p90 | share <= 10%):")
    for label, sub in (("All", val),
                       ("Gaussian", [r for r in val if r["route"] == "GAUSSIAN_10_STEP"]),
                       ("NGQ", [r for r in val if r["route"] == "NGQ_11_STEP"])):
        line = [f"  {label:9s} n={len(sub):5d}"]
        for k in ("dyn", "noise", "ret"):
            v = [r[k] for r in sub]
            line.append(f"{k}: {_q(v, .5):.2f}% | {_q(v, .9):.2f}% | {_share(v, 10):.1f}%")
        print("  ".join(line))
    print("\nValid-window accuracy by suite (median | p90):")
    for s in SUITES:
        sub = [r for r in val if r["suite"] == s]
        print(f"  {s} n={len(sub):5d}  dyn {_q([r['dyn'] for r in sub], .5):.2f}% | {_q([r['dyn'] for r in sub], .9):.2f}%"
              f"  noise {_q([r['noise'] for r in sub], .5):.2f}% | {_q([r['noise'] for r in sub], .9):.2f}%"
              f"  ret {_q([r['ret'] for r in sub], .5):.3f}% | {_q([r['ret'] for r in sub], .9):.3f}%"
              f"  horizon {sum(1 for r in rows if r['suite'] == s and r['kind'] == 'horizon')}"
              f"  pole {sum(1 for r in rows if r['suite'] == s and r['kind'] == 'pole')}")
    un = [r for r in rows if not r["shaded"]]
    print("\nShaded conditions by kind:")
    for kind in ("horizon", "pole"):
        sub = [r for r in rows if r["kind"] == kind]
        print(f"  {kind:8s}: {len(sub)} conditions | configs {len({r['config_id'] for r in sub})} | "
              f"routes {sorted({r['route'] for r in sub})} | behaviors {sorted({r['behavior'] for r in sub})} | "
              f"T_max = 0: {sum(r['no_window'] for r in sub)}")
    print("\nHalf-split self-discrepancy and DMFT noise error (median | p75):")
    print(f"  no T_max (full T)               : split {_q([r['split_all'] for r in un], .5):.2f}% | {_q([r['split_all'] for r in un], .75):.2f}%"
          f"   DMFT noise {_q([r['noise'] for r in un], .5):.2f}% | {_q([r['noise'] for r in un], .75):.2f}%")
    for kind in ("horizon", "pole"):
        sub = [r for r in rows if r["kind"] == kind]
        win = [r for r in sub if not r["no_window"]]
        print(f"  {kind:8s} t <= T_max          : split {_q([r['split_left'] for r in win], .5):.2f}% | {_q([r['split_left'] for r in win], .75):.2f}%"
              f"   DMFT noise {_q([r['noise'] for r in win], .5):.2f}% | {_q([r['noise'] for r in win], .75):.2f}%"
              f"   DMFT dyn {_q([r['dyn'] for r in win], .5):.2f}%")
        print(f"  {kind:8s} t >  T_max          : split {_q([r['split_right'] for r in sub], .5):.2f}% | {_q([r['split_right'] for r in sub], .75):.2f}%"
              f"   peak {_q([r['split_right_peak'] for r in sub], .5):.2f}% | {_q([r['split_right_peak'] for r in sub], .75):.2f}%"
              f"   DMFT noise full-T {_q([r['full_noise'] for r in sub], .5):.2f}% | {_q([r['full_noise'] for r in sub], .75):.2f}%")
        tm = [r["t_max"] for r in sub]
        print(f"  {kind:8s} T_max median {_q(tm, .5):.1f} (min {min(tm):.1f}, max {max(tm):.1f})")

def main() -> int:
    rows = collect()
    write_suite_csv(rows)
    report(rows)
    print(f"\nWrote {OUT_CSV.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
