#!/usr/bin/env python3
"""
Aggregate every certified experimental condition (264 configurations x 104 conditions) into the
statistics reported in the top-level README.

Reads   examples/<Vxxxx>_*/04_compute_and_curves/results/<Vxxxx>_macro_micro_averaged_curves.json.gz
Writes  data/v0001_v0264_suite_summary.csv   (one row per configuration x suite)
Prints  valid-window medians and 90th percentiles by route and suite, plus
        event counts and cutoff times, separately for each comparison protocol.

Definitions
- Both sides must report the same positive outer step. Cramer horizons include equality.
  A pole, numerical failure or unreliable half split excludes the event batch. A window
  ending before the first batch contributes no errors. Revised archives record the
  actual final eligible transition. Earlier archives retain their original protocol
  and are summarized separately after removal of first-batch proxies.
- Half-split discrepancy: 0.5 * ||Cov_A - Cov_B||_F / ||Cov_full||_F, where Cov_A and Cov_B are the
  empirical noise covariances of two disjoint halves (5,000 + 5,000) of the 10,000 microscopic
  trajectories. This diagnostic is separate from the discrepancy to the predicted covariance.
"""
from __future__ import annotations

import csv
import gzip
import json
import math
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = REPO_ROOT / "examples"
OUT_CSV = REPO_ROOT / "data" / "v0001_v0264_suite_summary.csv"
SUITES = ["S1", "S2", "S3", "S4", "S5", "S6", "S7"]
CONFIG_IDS = {f"V{i:04d}" for i in range(1, 265)}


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


def _median_in_window(curve: List[Dict[str, Any]], key: str, lo: float, hi: float) -> Optional[float]:
    xs = []
    for p in curve:
        t, v = _num(p.get("t")), _num(p.get(key))
        if t is not None and v is not None and lo < t <= hi:
            xs.append(v)
    return _q(xs, 0.5) if xs else None


def window_info(meta: Dict[str, Any]) -> Tuple[Optional[str], float, float]:
    """Return the limiting event, its boundary, and the last eligible batch endpoint."""
    horizon = float(meta.get("T_horizon", 1000))
    batch = int(meta["batch_B"])
    if meta.get("innate_gauss_pole"):
        return "pole", 0.0, 0.0
    events = (
        ("pole", "macro_pole_cross_t"), ("numerical", "numerical_overflow_t"),
        ("numerical", "macro_numerical_overflow_t"), ("split", "empirical_mc_breakdown_t"),
        ("split", "macro_split_unstable_t"),
    )
    bounds = []
    for kind, field in events:
        t = _num(meta.get(field))
        if t is not None and 0 <= t <= horizon:
            bounds.append((kind, t, max(0, math.ceil(t / batch)-1) * batch))
    t_max = _num(meta.get("theoretical_T_max"))
    if t_max is not None and t_max < horizon:
        kind = "horizon" if meta.get("c2_satisfied_at_origin") is False else "pole"
        bounds.append((kind, t_max, math.floor(t_max / batch) * batch))
    end = _num(meta.get("valid_window_end_t"))
    if end is not None and end < horizon and all(end < item[2] for item in bounds):
        bounds.append(("truncated", end, end))
    bounds.append((None, horizon, horizon))
    return min(bounds, key=lambda item: (item[2], item[1]))


def collect() -> List[Dict[str, Any]]:
    """Read available configuration archives, including a partial download."""
    if __package__:
        from .export_certified_benchmark_summary import _protocol
    else:
        from export_certified_benchmark_summary import _protocol

    rows: List[Dict[str, Any]] = []
    for d in sorted(p for p in EXAMPLES.glob("V0*_*") if p.is_dir()):
        cid = d.name.split("_", 1)[0]
        gz = d / "04_compute_and_curves" / "results" / f"{cid}_macro_micro_averaged_curves.json.gz"
        if not gz.exists():
            continue
        manifest = json.loads((d / "00_audit" / "workflow_run_manifest.json").read_text(encoding="utf-8"))
        summary = json.loads(gz.with_name(f"{cid}_master_compute_summary.json").read_text(encoding="utf-8"))
        _protocol(d, manifest, summary)
        def unique_keys(pairs):
            obj = dict(pairs)
            if len(obj) != len(pairs):
                raise ValueError(f"Duplicate JSON key in {gz.name}")
            return obj

        with gzip.open(gz, "rt", encoding="utf-8") as fh:
            payload = json.load(fh, object_pairs_hook=unique_keys)
        expected = {r["cell_id"]: r["suite_id"] for r in summary["conditions"]}
        if (manifest["config_id"] != cid or summary["config_id"] != cid
                or len(summary["conditions"]) != 104 or len(expected) != 104):
            raise ValueError(f"{cid} requires 104 unique conditions in its benchmark summary")
        if payload.keys() != expected.keys():
            raise ValueError(f"{cid} missing conditions {sorted(expected.keys() - payload.keys())}, "
                             f"unexpected conditions {sorted(payload.keys() - expected.keys())}")
        route = manifest["dmft_route"]
        behavior = manifest["config_spec"]["behavior"]
        for cell_id, entry in payload.items():
            m = entry["meta"]
            if m["cell_id"] != cell_id or m["suite_id"] != expected[cell_id]:
                raise ValueError(f"{cid} inconsistent condition {cell_id} or suite in {gz.name}")
            mic = entry.get("micro_averaged_curve") or []
            kind, t_max, end = window_info(m)
            shaded = kind is not None
            no_window = end < m["batch_B"] or m.get("valid_checkpoint_count") == 0
            r = {
                "config_id": cid, "route": route, "behavior": behavior, "cell_id": m["cell_id"],
                "suite": str(m["suite_id"])[:2], "t_max": t_max, "shaded": shaded, "kind": kind,
                "no_window": no_window, "valid_end": end,
                "protocol": m.get("comparison_protocol", "legacy"),
                "return_protocol": m.get("return_protocol", "legacy"),
                "dyn": _num(m.get("pre_Tmax_dyn_l2_err_pct")),
                "noise": _num(m.get("pre_Tmax_noise_frob_err_pct")),
                "ret": _num(m.get("return_pi_curve_l2_err_pct")),
                "full_noise": _num(m.get("full_T1000_noise_frob_err_pct")),
                "split_left": None, "split_right": None, "split_right_peak": None, "split_all": None,
            }
            if no_window:
                r.update(dyn=None, noise=None, ret=None)
            if shaded:
                r["split_left"] = _median_in_window(mic, "half_split_cov_discrepancy_pct", 0.0, end)
                r["split_right"] = _median_in_window(mic, "half_split_cov_discrepancy_pct", end, 1e12)
                peak = [_num(p.get("half_split_cov_discrepancy_pct")) for p in mic
                        if _num(p.get("t")) is not None and p["t"] > end]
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
                    "max_dyn_l2_err_pct", "max_noise_frob_err_pct",
                    "protocol", "return_protocol", "conditions_with_checkpoints", "conditions_with_returns",
                    "conditions_split", "conditions_numerical", "conditions_truncated"])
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
                        fmt(max([x for x in noi if x is not None], default=None)), sub[0]["protocol"],
                        sub[0]["return_protocol"], len(val), sum(x is not None for x in ret),
                        *(sum(r["kind"] == k for r in sub) for k in ("split", "numerical", "truncated"))])


def report(rows: List[Dict[str, Any]]) -> None:
    protocols = sorted({r["protocol"] for r in rows})
    if len(protocols) > 1:
        for protocol in protocols:
            report([r for r in rows if r["protocol"] == protocol])
        return
    if not protocols:
        print("No archived curves")
        return
    print(f"Protocol {protocols[0]} | returns {rows[0]['return_protocol']}")
    val = [r for r in rows if not r["no_window"]]
    print(f"Configurations: {len({r['config_id'] for r in rows})} | conditions: {len(rows)} | "
          f"with a valid window: {len(val)} | no valid update: {sum(r['no_window'] for r in rows)} | "
          f"quenched horizon: {sum(r['kind'] == 'horizon' for r in rows)} | Gaussian pole: {sum(r['kind'] == 'pole' for r in rows)}")
    def pair(sub, key):
        vals = [r[key] for r in sub if r[key] is not None]
        if not vals:
            return "n/a (0)"
        return f"{_q(vals, .5):.3f}% / {_q(vals, .90):.3f}% ({len(vals)})"

    print("\nValid-window accuracy by route and suite, median / p90 (measured conditions)")
    for label, sub in (("All", val),
                       ("Gaussian", [r for r in val if r["route"] == "GAUSSIAN_10_STEP"]),
                       ("NGQ", [r for r in val if r["route"] == "NGQ_11_STEP"]),
                       *((s, [r for r in val if r["suite"] == s]) for s in SUITES)):
        metrics = " | ".join(f"{k} {pair(sub, k)}" for k in ("dyn", "noise", "ret"))
        print(f"  {label:9s} n={len(sub):5d}  {metrics}")
    print("\nShaded conditions by kind:")
    for kind in ("horizon", "pole", "split", "numerical", "truncated"):
        sub = [r for r in rows if r["kind"] == kind]
        print(f"  {kind:8s}: {len(sub)} conditions | configs {len({r['config_id'] for r in sub})} | "
              f"routes {sorted({r['route'] for r in sub})} | behaviors {sorted({r['behavior'] for r in sub})} | "
              f"no valid update: {sum(r['no_window'] for r in sub)}")
        if not sub:
            continue
        tm = [r["t_max"] for r in sub]
        print(f"  {kind:9s} cutoff median {_q(tm, .5):.1f} (min {min(tm):.1f}, max {max(tm):.1f})")


def _check_complete(rows: List[Dict[str, Any]]) -> None:
    by_config = defaultdict(list)
    for row in rows:
        by_config[row["config_id"]].append(row)
    if by_config.keys() != CONFIG_IDS:
        missing = ", ".join(sorted(CONFIG_IDS - by_config.keys()))
        extra = ", ".join(sorted(by_config.keys() - CONFIG_IDS))
        raise ValueError(f"Missing configurations or curve archives: {missing or 'none'}. "
                         f"Unexpected configurations: {extra or 'none'}. "
                         "Extract the matching V0001-V0264 curve archives at the repository root.")
    for cid, records in by_config.items():
        counts = Counter(r["cell_id"] for r in records)
        duplicates = [key for key, count in counts.items() if count > 1]
        if len(counts) != 104 or duplicates:
            raise ValueError(f"{cid} has {len(counts)} unique conditions, expected 104. "
                             f"Duplicate conditions: {duplicates}")
        suites = {r["suite"] for r in records}
        if suites != set(SUITES):
            raise ValueError(f"{cid} missing suites {sorted(set(SUITES) - suites)}, "
                             f"unexpected suites {sorted(suites - set(SUITES))}")


def main() -> int:
    try:
        rows = collect()
        _check_complete(rows)
    except (ValueError, OSError, KeyError, EOFError) as exc:
        print(f"Cannot rebuild {OUT_CSV.name}. {exc}", file=sys.stderr)
        return 2
    write_suite_csv(rows)
    report(rows)
    print(f"\nWrote {OUT_CSV}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
