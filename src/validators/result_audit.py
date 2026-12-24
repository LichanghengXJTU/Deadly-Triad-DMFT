"""Validate the downloaded evidence before release. Keep per-condition measurements independent of error magnitude."""

from __future__ import annotations

import csv
import gzip
import hashlib
import json
import math
import statistics
import zlib
from pathlib import Path

from core.config_catalog import ConfigCatalog, compute_c2_and_tmax_theory

PROTOCOL = "full_state_same_outer_step_v2"
RETURN = "J1000_uniform_gamma_0.995"
ROOT = Path(__file__).resolve().parents[2]


def _require(condition, label):
    if not condition:
        raise ValueError(label)


def _finite(x):
    return type(x) in (int, float) and math.isfinite(x)


def _same(actual, expected, label, tol=1e-10):
    if _finite(actual) and _finite(expected):
        _require(math.isclose(actual, expected, rel_tol=1e-11, abs_tol=tol), label)
    else:
        _require(type(actual) is type(expected) and actual == expected, label)


def _pct(num, den):
    _require(_finite(num) and _finite(den) and min(num, den) >= 0, "invalid error norms")
    return (num / den) * 100 if den else None


def _summary(values, reduce=statistics.median):
    values = [x for x in values if x is not None]
    return round(reduce(values), 4) if values else None


def _check_curve(points, row, micro, metrics, tracked):
    batch, horizon = row["batch_B"], row["T_horizon"]
    steps = horizon // batch
    _require(0 < len(points) <= steps + 1, "unexpected curve length")
    for n, point in enumerate(points):
        _require((point["n"], point["t"]) == (n, n * batch), f"misaligned curve at n={n}")
        _require(all(v is None or isinstance(v, bool) or _finite(v) for v in point.values()), "invalid curve value")
        evaluated = n in (0, 1, steps) or n % max(1, steps // 20) == 0
        _require(point["return_evaluated"] is evaluated, f"return schedule at n={n}")
        for metric in metrics + ["max_vs"] + (["max_gap_var"] if tracked else []):
            _require(_finite(point[metric]) and point[metric] >= 0, f"{metric} at n={n}")
        if not micro and row["solver_backend"] == "CLOSED_GAUSSIAN_10_STEP" and tracked:
            _require(_finite(point["max_cond_gap_var"]) and point["max_cond_gap_var"] >= 0,
                     f"conditional gap variance at n={n}")
        for key in ("return_pi", "return_mu"):
            _require(_finite(point[key]) if evaluated else point[key] is None, f"{key} at n={n}")
    failure = row["numerical_overflow_t" if micro else "macro_numerical_overflow_t"]
    if failure is not None:
        _same(failure, len(points) * batch, "numerical failure must immediately follow last valid step")
        _require(failure <= horizon, "failure beyond horizon")
        if micro:
            _require(row["micro_failure_block"] and row["micro_failure_reason"], "missing micro failure details")
            if row["micro_failure_reason"] == "nonfinite":
                _require(1 <= row["micro_failure_count"] <= row["R_traj"]
                         and 0 <= row["micro_failure_first_trajectory"] < row["R_traj"], "invalid failed trajectory")
    elif len(points) <= steps:
        _require(not micro and row["macro_pole_cross_t"] == points[-1]["t"], "unexplained early termination")
    split_key = "half_split_cov_discrepancy_pct" if micro else "particle_half_split_cov_discrepancy_pct"
    if micro or row["solver_backend"].startswith("QUENCHED"):
        vals = [(p["t"], p[split_key]) for p in points if p[split_key] is not None]
        _require(all(_finite(v) and v >= 0 for _, v in vals), "invalid half-split data")
        first = next((t for t, v in vals if v > 50), None)
        _same(row["empirical_mc_breakdown_t" if micro else "macro_split_unstable_t"], first, split_key)
        if micro:
            peak = max((v for _, v in vals), default=None)
            _same(row["max_mc_half_split_cov_pct"], round(peak, 3) if peak is not None else None, "peak half split")


def _check_markov_psd(info, batch, horizon):
    """Validate the recorded quadrature retries and any subsequent PSD corrections."""
    nodes = info["nodes_after_refinement"]
    _require(type(nodes) is int and nodes > 0, "invalid refined quadrature size")
    for stage in ("before_refinement", "applied"):
        stats = info[stage]
        count, components = stats["batches"], stats["component_count"]
        _require(type(count) is int and 0 <= count <= horizon // batch, "invalid PSD batch count")
        _require(type(components) is int and count <= components <= count * 2 * 128,
                 "invalid PSD component count")
        minimum = stats["raw_min_eigenvalue"]
        _require(_finite(minimum) and (minimum < 0 if count else minimum == 0), "invalid PSD eigenvalue")
        for key in ("worst_component", "worst_total"):
            event = stats[key]
            if not count:
                _require(event is None, "unexpected PSD event")
                continue
            _require(isinstance(event, dict) and type(event["n"]) is int and 0 < event["n"] <= horizon // batch
                     and event["t"] == event["n"] * batch, "misaligned PSD event")
            _require(_finite(event["relative_pct"]) and event["relative_pct"] >= 0, "invalid PSD change")
            if key == "worst_component":
                _require(event["phase"] in (0, 1) and type(event["state_index"]) is int
                         and 0 <= event["state_index"] < 128 and _finite(event["mass"]) and event["mass"] > 0,
                         "invalid PSD component")
                _require(_finite(event["raw_min_eigenvalue"]) and minimum <= event["raw_min_eigenvalue"] < 0,
                         "invalid component eigenvalue")
    _require(info["applied"]["batches"] <= info["before_refinement"]["batches"],
             "PSD correction without quadrature retry")


def _audit_cell(entry, row, cell, spec):
    for key in ("cell_id", "suite_id", "env", "feature", "N_dim", "R_traj", "batch_B", "T_horizon",
                "gamma", "sigma_pi", "sigma_mu", "delta_m", "eta_w", "eta_pi", "eta_y", "eta_f",
                "eta_mu_track", "micro_table_seed", "macro_table_seed", "macro_kernel_mode"):
        _same(row[key], cell[key], key)
    _same(row["comparison_protocol"], PROTOCOL, "comparison protocol")
    _same(row["return_protocol"], RETURN, "return protocol")
    _same(row["Q_particles_requested"], cell["Q_particles"], "requested quadrature order")
    _same(row["Q_particles"], max(cell["Q_particles"], 25600) if spec.has_emphatic_trace
          else None, "actual NGQ particle count")
    for key in ("gaussian_state_nodes", "gaussian_return_nodes", "gaussian_norm_nodes"):
        _require(row[key] is None if spec.has_emphatic_trace else type(row[key]) is int and row[key] > 0, key)
    backend = "QUENCHED_CRAMER_FUNCTIONAL_NGQ_11_STEP" if spec.has_emphatic_trace else "CLOSED_GAUSSIAN_10_STEP"
    _same(row["solver_backend"], backend, "wrong macro route")
    names = [x for x in spec.active_sectors if x != "theta_mu" or spec.has_tracked_beta]
    _same(row["active_movable_sectors"], "+".join(names), "active sectors")
    matched = cell["macro_kernel_mode"] == "matched_gram" and cell["micro_table_seed"] == cell["macro_table_seed"]
    _same(row["metric_space"], "parameter" if matched else "field", "comparison basis")

    metrics = ["w_norm", "w_rms", "theta_norm", "theta_rms", "mu_norm"]
    for key, active in (("eta_norm", spec.has_learned_eta), ("trace_norm", spec.has_emphatic_trace),
                        ("exact_norm", "exact" in (spec.kc, spec.ka)), ("y_norm", spec.has_aux_y)):
        if active:
            metrics.append(key)
    mic, mac = entry["micro_averaged_curve"], entry["macro_dmft_curve"]
    if spec.has_emphatic_trace and spec.sampling == "T":
        for curve in (mic, mac):
            for pt in curve:
                for prefix in ("", "terminal_"):
                    mean, rms = pt[prefix + "trace_norm"], pt[prefix + "trace_rms"]
                    _require(_finite(mean) and _finite(rms) and 0 <= mean <= (1 + 1e-11) * rms,
                             f"Invalid {prefix}trace statistic")
            _same(curve[0]["trace_norm"], curve[0]["terminal_trace_norm"], "initial trace")
    _check_curve(mic, row, True, metrics, spec.has_tracked_beta)
    _check_curve(mac, row, False, metrics, spec.has_tracked_beta)

    dominance = entry["first_split_dominance"]
    if row["empirical_mc_breakdown_t"] is None:
        _require(dominance is None, "unexplained half-split attribution")
    else:
        _same(dominance["t"], row["empirical_mc_breakdown_t"], "first split time")
        _same(dominance["n"] * cell["batch_B"], dominance["t"], "first split index")
        _require(set(dominance["blocks"]) == set(names + ["joint"]), "missing first split sectors")
        for block in dominance["blocks"].values():
            if block is not None:
                _require(0 <= block["trajectory_index"] < cell["R_traj"]
                         and 0 < block["share_pct"] <= 100, "invalid first split contribution")

    theory = compute_c2_and_tmax_theory(spec, cell["gamma"], cell["delta_m"], cell["sigma_pi"],
                                        cell["sigma_mu"], cell["R_traj"], cell["T_horizon"])
    cutoff = row["theoretical_T_max"]
    _same(cutoff, theory["theoretical_T_max_cramer"], "theoretical horizon", tol=5.1e-5)
    d2 = 2 * cell["sigma_mu"] ** 2 - cell["sigma_pi"] ** 2
    _same(row["D_2"], round(d2, 6), "D_2")
    if spec.behavior != "B":
        _same(row["v_crit"], round(d2 / 2, 6), "Gaussian variance threshold")
        _same(row["c2_satisfied_at_origin"], theory["c2_satisfied_at_origin"], "origin C2")
        m2 = theory["M2_mellin"]
        _same(row["M2_mellin"], m2 if _finite(m2) else None, "Mellin second moment", tol=5.1e-7)
        sp2, sm2 = cell["sigma_pi"] ** 2, cell["sigma_mu"] ** 2
        p_pole = sp2 / (sp2 - sm2) if sp2 > sm2 else None
        _same(row["pareto_p_pole"], p_pole, "moment pole", tol=5.1e-6)
        _same(row["kesten_kappa"], theory["kesten_kappa"] if spec.has_emphatic_trace else None,
              "Kesten root", tol=5.6e-6)
    innate = d2 <= 1e-12 and spec.behavior != "B"
    _same(row["innate_gauss_pole"], innate, "innate pole")
    pole = 0 if innate else None
    if spec.behavior != "B" and not spec.has_emphatic_trace:
        pole = next((p["t"] for p in mac if p["max_cond_gap_var"] >= d2 / 2), None)
    _same(row["macro_pole_cross_t"], pole, "gap variance pole")
    reference_pole = crossing = None
    if spec.has_emphatic_trace and spec.behavior != "B":
        if innate:
            crossing = 0
        else:
            _require(all(_finite(p["tracked_log_m2"]) for p in mac), "missing dynamic second moment")
            crossing = next((p["t"] for p in mac if p["tracked_log_m2"] >= 0), None)
            if not theory["c2_satisfied_at_origin"]:
                crossing = 0
            reference_pole = next((p["t"] for p in mac if p["max_gap_var"] >= d2 / 2), None)
    _same(row["gaussian_reference_pole_t"], reference_pole, "Gaussian reference for NGQ")
    _same(row["dynamic_c2_cross_t"], crossing, "dynamic C2 crossing")
    if spec.has_emphatic_trace and spec.behavior == "D":
        _same(row["dynamic_m2_protocol"], {"M": "next_action_carried_state",
              "T": "next_action_uniform_reset"}[spec.sampling], "conditional state for trace moment")
    peak_m2 = None
    if spec.has_emphatic_trace and spec.behavior != "B" and not innate:
        try:
            peak_m2 = max(theory["M2_mellin"], math.exp(max(p["tracked_log_m2"] for p in mac)))
        except OverflowError:
            pass  # Nonrepresentable moments are exported as null.
    _same(row["max_dynamic_M2"], peak_m2, "dynamic trace second moment", tol=5.1e-7)
    # The regime determines which measurements enter the reported high-N medians.
    from templates.remote_grid_runner import classify_regime_category
    category = classify_regime_category(
        cell, {"innate_gauss_pole": innate, "c2_satisfied_at_origin": row["c2_satisfied_at_origin"]},
        {"macro_pole_cross_t": pole, "split_unstable_t": row["macro_split_unstable_t"],
         "numerical_overflow_t": row["macro_numerical_overflow_t"]},
        {"empirical_breakdown_t": row["empirical_mc_breakdown_t"],
         "numerical_overflow_t": row["numerical_overflow_t"]}, crossing)
    _same(row["regime_category"], category, "regime category")

    # Recompute the window by enumeration, independently of the runner's rounding.
    last = min(mic[-1]["t"], mac[-1]["t"])
    _same(row["last_common_t"], last, "last common step")
    exclusive = [row[k] for k in ("macro_pole_cross_t", "numerical_overflow_t", "macro_numerical_overflow_t",
                                   "empirical_mc_breakdown_t", "macro_split_unstable_t") if row[k] is not None]
    pairs = [(i, m) for i, m in zip(mic[1:], mac[1:])
             if (cutoff is None or i["t"] <= cutoff) and all(i["t"] < t for t in exclusive)]
    end = pairs[-1][0]["t"] if pairs else 0
    _same(row["valid_window_end_t"], end, "valid window endpoint")
    causes = ((pole, "gaussian_pole"), (row["numerical_overflow_t"], "micro_numerical_failure"),
              (row["macro_numerical_overflow_t"], "macro_numerical_failure"),
              (row["empirical_mc_breakdown_t"], "micro_half_split"),
              (row["macro_split_unstable_t"], "macro_half_split"), (cutoff, "theoretical_horizon"))
    reason = min(((t, name) for t, name in causes if t is not None
                  and (t <= end + cell["batch_B"] if name != "theoretical_horizon" else t < end + cell["batch_B"])),
                 key=lambda pair: pair[0], default=(None, "complete"))[1]
    if end == cell["T_horizon"]:
        reason = "complete"
    _same(row["valid_window_reason"], "innate_pole" if innate else reason, "window cause")
    _same(row["full_T1000_noise_excess_over_mc_pct"], None, "undocumented noise correction")
    ratio = 1.0
    for key in ("w_norm", "theta_norm"):
        peak = max((min(i[key], a[key]) for i, a in pairs), default=0.0)
        eps = max(0.1, peak * 0.05)
        for i, a in pairs:
            lo, hi = sorted((i[key], a[key]))
            if math.isfinite(hi + eps):
                measured = (hi + eps) / (lo + eps)
            else:
                # Independent check of the scaled sum used by the grid runner.
                from decimal import Decimal
                measured = float((Decimal(hi) + Decimal(eps)) / (Decimal(lo) + Decimal(eps)))
            _require(math.isfinite(measured), "nonfinite norm ratio")
            ratio = max(ratio, measured)
    _same(row["valid_window_norm_order_ratio"], round(ratio, 4) if pairs else None, "norm ratio")
    returns = [p for p in pairs if p[0]["return_evaluated"] and p[1]["return_evaluated"]]
    _same(row["valid_return_count"], len(returns), "number of paired returns")
    _same(row["final_return_n"], returns[-1][0]["n"] if returns else None, "last paired return")
    for idx, arm in enumerate(("micro", "macro")):
        for key in ("return_pi", "return_mu"):
            value = round(returns[-1][idx][key], 5) if returns else None
            _same(row[f"final_{key}_{arm}"], value, f"final {key} {arm}")
    for metric in metrics + ["return_pi", "return_mu"]:
        obs = returns if metric.startswith("return") else pairs
        err = _pct(math.hypot(*(x[metric] - y[metric] for x, y in obs)), math.hypot(*(x[metric] for x, _ in obs)))
        _same(row[f"{metric}_curve_l2_err_pct"], round(err, 4) if err is not None else None, metric)

    batch, horizon = row["batch_B"], row["T_horizon"]
    steps = horizon // batch
    expected = sorted(n for n in {1, steps // 4, steps // 2, 3 * steps // 4, steps} if 0 < n * batch <= last)
    diagnostics = entry["checkpoint_diagnostics"]
    _require([d["n"] for d in diagnostics] == expected, "missing or extra common checkpoints")
    for d in diagnostics:
        _same(d["t"], d["n"] * batch, "checkpoint time")
        _same(d["in_window"], d["t"] <= end, "checkpoint eligibility")
        _same(d["micro_spread_pct"], _pct(d["micro_spread_rms"], d["micro_mean_norm"]), "trajectory spread")
        if matched:
            _same(d["micro_mean_norm"], d["dyn_reference"], "physical mean reference")
        blocks = d["covariance_block_frobenius"]
        _require(set(blocks) == {f"{a}/{b}" for a in names for b in names}, "missing covariance blocks")
        for key in ("difference", "micro", "macro"):
            _require(all(_finite(v[key]) and v[key] >= 0 for v in blocks.values()), "invalid block norm")
        for key, norm in (("difference", "noise_difference"), ("micro", "noise_reference")):
            _same(d[norm], math.hypot(*(v[key] for v in blocks.values())), norm)
        # Cross-covariances A/B and B/A are transposes. Their Frobenius norms
        # agree, including those of the differences. Allow FP64 contraction noise.
        for name, v in blocks.items():
            reverse = blocks["/".join(reversed(name.split("/")))]
            lo, hi = sorted((v["micro"], v["macro"]))
            tol = max(1.0, hi, v["difference"]) * 1e-8
            _require(all(abs(v[key] - reverse[key]) <= tol for key in ("micro", "macro", "difference")),
                     "covariance transpose mismatch " + name)
            _require(hi - lo - tol <= v["difference"] <= hi + lo + tol,
                     "covariance triangle inequality " + name)
        for metric, prefix in (("dyn_l2", "dyn"), ("charge_dyn_l2", "charge"), ("noise_frob", "noise"),
                               ("field_dyn_l2", "field_dyn"), ("field_noise_frob", "field_noise")):
            _same(d[f"{metric}_err_pct"], _pct(d[f"{prefix}_difference"], d[f"{prefix}_reference"]), metric)
    eligible = [d for d in diagnostics if d["in_window"]]
    _same(row["valid_checkpoint_count"], len(eligible), "valid checkpoint count")
    _same(row["max_valid_micro_spread_pct"], max((d["micro_spread_pct"] for d in eligible
                                                if d["micro_spread_pct"] is not None), default=None), "peak spread")
    for metric in ("dyn_l2", "charge_dyn_l2", "noise_frob"):
        key = f"{metric}_err_pct"
        _same(row[f"pre_Tmax_{key}"], _summary((d[key] for d in eligible), statistics.mean), key)
    for metric in ("dyn_l2", "noise_frob", "field_dyn_l2", "field_noise_frob"):
        key = f"{metric}_err_pct"
        avg = _summary((d[key] for d in diagnostics), statistics.mean) if last == horizon else None
        _same(row[f"full_T1000_{key}"], avg, f"full {key}")

    sample = entry["sampled_target_return"]
    _same(sample["trajectories"], cell["R_traj"], "sampled return count")
    target = next(p for p in reversed(mic) if p["return_evaluated"])
    for field in ("n", "t"):
        _same(sample[field], target[field], f"sampled return {field}")
    _same(sample["exact_mean"], target["return_pi"], "sampled return reference")
    _same(sample["mean_residual"], sample["sample_mean"] - sample["exact_mean"], "sampled return residual")
    se = sample["residual_standard_error"]
    _require(_finite(se) and se >= 0, "sampled return standard error")
    for src, dst in (("mean_residual", "residual"), ("residual_standard_error", "se"), ("n", "n")):
        _same(sample[src], row[f"sampled_target_return_{dst}"], dst)

    # Validate the measurements and retain the same fields for all 104 conditions.
    psd = entry.get("markov_psd_audit")
    if psd is not None:
        _require(spec.sampling == "M" and not spec.has_emphatic_trace, "unexpected Markov PSD diagnostics")
        _check_markov_psd(psd, cell["batch_B"], cell["T_horizon"])
    worst = max((d for d in eligible if d["noise_frob_err_pct"] is not None),
                key=lambda d: d["noise_frob_err_pct"], default={})
    blocks = worst.get("covariance_block_frobenius", {})
    largest = max(blocks, key=lambda k: blocks[k]["difference"], default=None)
    return dict(cell_id=cell["cell_id"], valid_window_end_t=end,
                peak_noise_n=worst.get("n"), peak_noise_pct=worst.get("noise_frob_err_pct"),
                peak_noise_reference=worst.get("noise_reference"), largest_noise_difference_block=largest,
                peak_conditional_gap_variance=max((p["max_cond_gap_var"] for p in mac
                                                   if "max_cond_gap_var" in p), default=None),
                peak_gap_variance=max((p["max_gap_var"] for p in mac if p.get("max_gap_var") is not None), default=None),
                gaussian_threshold=row["v_crit"],
                valid_checkpoint_count=len(eligible), dyn_pct=row["pre_Tmax_dyn_l2_err_pct"],
                charge_dyn_pct=row["pre_Tmax_charge_dyn_l2_err_pct"], noise_pct=row["pre_Tmax_noise_frob_err_pct"],
                return_pct=row["return_pi_curve_l2_err_pct"], half_split_peak_pct=row["max_mc_half_split_cov_pct"],
                first_split_dominance=dominance, markov_psd_audit=psd,
                window_reason=row["valid_window_reason"], dynamic_c2_cross_t=crossing,
                macro_pole_cross_t=pole, numerical_overflow_t=row["numerical_overflow_t"],
                macro_numerical_overflow_t=row["macro_numerical_overflow_t"])


def _check_aggregates(rows, agg):
    """Rebuild the input to the quantitative checks from per-condition measurements."""
    main = [r for r in rows if r["suite_id"] == "S1_EnvFeature_4x4"]
    high = [r for r in rows if r["regime_category"] == "HIGH_N_GLOBAL_C2"]
    stress = [r for r in rows if r["regime_category"] == "STEPSIZE_TIMESCALE_STRESS"]
    _same(agg["c2_satisfied_cells_count"], len(high), "C2 count")
    _same(agg["no_return_in_window"], sum(not r["valid_return_count"] for r in rows), "return count")
    for arm, key in (("micro", "numerical_overflow_t"), ("macro", "macro_numerical_overflow_t")):
        _same(agg[arm + "_numerical_failures"], sum(r[key] is not None for r in rows), arm + " failures")

    def p95(values):
        ordered = sorted(values)
        pos = 0.95 * (len(ordered) - 1)
        lo, hi = math.floor(pos), math.ceil(pos)
        return ordered[lo] * (1 - (pos - lo)) + ordered[hi] * (pos - lo)

    for group, prefix in ((main, "env_feature_4x4"), (high, "c2_satisfied")):
        for label, key in (("dyn_l2_err_pct", "pre_Tmax_dyn_l2_err_pct"),
                           ("noise_full_matrix_err_pct", "pre_Tmax_noise_frob_err_pct")):
            for op, fn in (("median", statistics.median), ("p95", p95), ("max", max)):
                name = f"{prefix}_{op}_{label}"
                _same(agg[name], _summary((r[key] for r in group), fn), name)
            if group is main:
                name = f"env_feature_4x4_c2_max_{label}"
                _same(agg[name], _summary((r[key] for r in main if r in high), max), name)
    _require(not any("30kx30k" in key for key in agg), "fixed-size covariance label")
    pole = [r for r in rows if (_finite(r["theoretical_T_max"]) or not r["c2_satisfied_at_origin"]
                                or any(r[k] is not None for k in ("dynamic_c2_cross_t", "macro_pole_cross_t")))]
    _require("quenched_post_pole_median_field_dyn_err_pct" not in agg, "full horizon mislabeled as post-pole")
    _same(agg["c2_violated_or_finite_Tmax_cells_count"], len(pole), "finite window or pole count")
    _same(agg["c2_violated_pre_Tmax_median_dyn_l2_err_pct"],
          _summary(r["pre_Tmax_dyn_l2_err_pct"] for r in pole), "finite window dynamics")
    fields = [r["full_T1000_field_dyn_l2_err_pct"] for r in pole]
    _same(agg["supercritical_or_pole_full_T1000_median_field_dyn_l2_err_pct"],
          _summary(fields), "full horizon field median")
    _same(agg["supercritical_or_pole_full_T1000_field_cells_count"],
          sum(_finite(x) for x in fields), "full horizon field count")
    _same(agg["c2_violated_pre_Tmax_median_noise_full_matrix_err_pct"],
          _summary(r["pre_Tmax_noise_frob_err_pct"] for r in pole), "pole group covariance median")
    _same(agg["env_feature_4x4_median_return_l2_err_pct"],
          _summary(r["return_pi_curve_l2_err_pct"] for r in main), "return median")
    for group, prefix in ((rows, "global_valid_window"), (high, "c2_satisfied"), (stress, "timescale_stress")):
        _same(agg[prefix + "_max_norm_order_ratio"],
              _summary((r["valid_window_norm_order_ratio"] for r in group), max), prefix + " norm ratio")
    for key in ("c2_satisfied_p95_noise_excess_over_mc_pct", "env_feature_4x4_c2_max_noise_excess_over_mc_pct"):
        _same(agg[key], None, "unsupported empirical subtraction")


def _read_json(path: Path):
    def unique(items):
        obj = dict(items)
        _require(len(obj) == len(items), f"duplicate JSON key in {path.name}")
        return obj
    def invalid(value):
        raise ValueError(f"nonfinite {value} in {path.name}")
    stream = gzip.open if path.suffix == ".gz" else open
    with stream(path, "rt", encoding="utf-8") as src:
        return json.load(src, object_pairs_hook=unique, parse_constant=invalid)


def audit_results(config_id: str, results_dir: Path, grid: dict) -> dict:
    """Cross-check the 104-cell download, preserving all measured conditions."""
    from templates.remote_grid_runner import expand_grid_cells

    directory = Path(results_dir)
    label = config_id
    try:
        cells, suites, lines = expand_grid_cells(grid)
        spec = ConfigCatalog(ROOT / "data" / "linear_v_1584_configurations.tsv").get(config_id)
        ids = [c["cell_id"] for c in cells]
        _require((len(set(ids)), len(suites), len(lines)) == (104, 7, 16), "incorrect benchmark grid")
        _require(all(c["R_traj"] == 10000 and c["T_horizon"] == 1000 for c in cells), "incorrect R or T")
        _require(all(c["N_dim"] == 10000 or c["suite_id"].startswith("S7_") for c in cells), "incorrect N")
        summary = _read_json(directory / f"{config_id}_master_compute_summary.json")
        for key, value in (("config_id", config_id), ("total_grid_conditions", 104), ("total_suites", 7),
                           ("total_contrast_lines", 16), ("comparison_protocol", PROTOCOL), ("return_protocol", RETURN)):
            _same(summary[key], value, key)
        _require(summary["gpu_device"] and summary["gpu_device"] != "CPU" and summary["cuda_runtime"],
                 "production run lacks GPU evidence")
        for key, name in (("macro_code", "macro_dmft_impl.py"), ("micro_code", "micro_mc_impl.py"),
                          ("runner", "remote_grid_runner.py"), ("grid", "deadly_triad_grid.json")):
            path = directory.parent / name
            _same(summary[f"{key}_sha256"], hashlib.sha256(path.read_bytes()).hexdigest(), name)
        _require(_read_json(directory.parent / "deadly_triad_grid.json") == grid, "different grid on disk")
        archive = _read_json(directory / f"{config_id}_macro_micro_averaged_curves.json.gz")
        with (directory / f"{config_id}_grid_all_conditions_metrics.csv").open(encoding="utf-8", newline="") as fh:
            reader = csv.DictReader(fh)
            rows = list(reader)
            _require(len(set(reader.fieldnames)) == len(reader.fieldnames), "duplicated CSV columns")
        alias = directory / f"{config_id}_grid_28conditions_metrics.csv"
        if alias.exists():
            _require(alias.read_bytes() == (directory / f"{config_id}_grid_all_conditions_metrics.csv").read_bytes(),
                     "legacy CSV alias has different contents")
        records = summary["conditions"]
        _require(list(archive) == ids == [r["cell_id"] for r in records] == [r["cell_id"] for r in rows],
                 "archive/CSV/summary IDs or order disagree")
        measurements = []
        seed = grid["global_defaults"]["master_seed"]
        for index, (cell, row, flat) in enumerate(zip(cells, records, rows)):
            label = f"{config_id}/{cell['cell_id']}"
            entry = archive[cell["cell_id"]]
            _require(entry["meta"] == row, "inconsistent archive metadata")
            _require(flat == {k: "" if v is None else str(v) for k, v in row.items()}, "inconsistent CSV metadata")
            _same(entry["sampled_target_return"]["seed"], seed + index * 131 + 2000003, "return sample seed")
            if index == 0 and row["numerical_overflow_t"] is None:
                residual = row["explicit_10k_span_residual"]
                _require(_finite(residual) and 0 <= residual <= 1e-8, "explicit projection residual")
            measurements.append(_audit_cell(entry, row, cell, spec))

        label = config_id
        _require(len(summary["suite_summaries"]) == len(suites), "wrong suite count")
        for manifest, group in zip(suites, summary["suite_summaries"]):
            members = [r for r in records if r["suite_id"] == manifest["suite_id"]]
            _require(all(group[k] == v for k, v in manifest.items()), "wrong suite metadata")
            for reported, field in (("median_pre_Tmax_dyn_err_pct", "pre_Tmax_dyn_l2_err_pct"),
                                    ("median_pre_Tmax_noise_err_pct", "pre_Tmax_noise_frob_err_pct"),
                                    ("median_return_l2_err_pct", "return_pi_curve_l2_err_pct"),
                                    ("median_full_field_dyn_err_pct", "full_T1000_field_dyn_l2_err_pct")):
                _same(group[reported], _summary(r[field] for r in members), reported)
        contrast = _read_json(directory / f"{config_id}_contrast_lines_index.json")
        _require(len(contrast) == len(lines) and contrast == summary["contrast_lines"], "wrong contrast index")
        by_id = {r["cell_id"]: r for r in records}
        for source, result in zip(lines, contrast):
            for field in ("line_id", "primary_observable", "fixed_anchor", "title", "varying_axis"):
                _same(result[field], source[field], f"contrast {field}")
            _require(source["cell_ids"] == result["matched_cell_ids"] == [x["cell_id"] for x in result["points"]],
                     "wrong contrast cells")
            _same(result["median_dyn_l2_err_pct"], _summary(by_id[k]["pre_Tmax_dyn_l2_err_pct"]
                                                         for k in result["matched_cell_ids"]), "contrast median")
            for point in result["points"]:
                reference = by_id[point["cell_id"]]
                for key in ("env", "feature", "N_dim", "gamma", "delta_m", "sigma_pi", "sigma_mu", "batch_B",
                            "eta_w", "eta_pi", "macro_kernel_mode", "eta_ratio_pi_over_w",
                            "valid_window_reason", "valid_window_end_t", "valid_checkpoint_count", "final_return_n",
                            "final_return_pi_micro", "final_return_pi_macro", "final_return_mu_micro", "final_return_mu_macro"):
                    _same(point[key], reference[key], key)
                for key, field in (("valid_dyn_err_pct", "pre_Tmax_dyn_l2_err_pct"),
                                   ("valid_noise_err_pct", "pre_Tmax_noise_frob_err_pct")):
                    _same(point[key], reference[field], key)

        _check_aggregates(records, summary["aggregate_metrics"])
        empty = sum(r["valid_checkpoint_count"] == 0 for r in records)
        _same(summary["aggregate_metrics"]["no_checkpoint_in_window"], empty, "empty window count")
        return dict(config_id=config_id, conditions=len(records), valid_conditions=len(records)-empty,
                    empty_windows=empty, single_checkpoint_conditions=sum(r["valid_checkpoint_count"] == 1 for r in records),
                    numerical_failures=sum(x["numerical_overflow_t"] is not None or
                                           x["macro_numerical_overflow_t"] is not None for x in measurements),
                    condition_records=measurements)
    except (OSError, EOFError, zlib.error, KeyError, TypeError, ValueError, IndexError, ArithmeticError) as exc:
        raise ValueError(f"{label} result audit: {exc}") from exc


def render_comparison_report(summary: dict, audit: dict) -> str:
    """Render numerical evidence separately from the formula-only derivation PDF."""
    rows, cid = summary["conditions"], summary["config_id"]
    _same(cid, audit["config_id"], "report configuration")
    _same(len(rows), audit["conditions"], "report coverage")
    _same([r["cell_id"] for r in audit["condition_records"]], [r["cell_id"] for r in rows],
          "condition records")

    def fmt(v):
        return "n/a" if v is None else f"{v:.5g}"

    def stats(sub, key):
        values = [r[key] for r in sub if r[key] is not None]
        if not values:
            return "n/a (0)"
        return f"{fmt(statistics.median(values))} ({len(values)})"

    ngq = rows[0]["solver_backend"].startswith("QUENCHED")
    counts = sorted({r["Q_particles"] for r in rows}) if ngq else []
    route = (f"NGQ-DMFT uses Q = {', '.join(map(str, counts))} particles."
             if ngq else "Gaussian DMFT integrates observables over the predicted field law.")
    initialization = ""
    spec = ConfigCatalog(ROOT / "data" / "linear_v_1584_configurations.tsv").get(cid)
    if spec.behavior == "D":
        offsets = sorted({r["delta_m"] for r in rows if r["suite_id"] == "S1_EnvFeature_4x4"})
        initialization = (
            " The classification reference starts with a behavior offset of 0.3. "
            "Both solvers start the target offset at zero and the behavior offset at the condition's "
            f"delta_m. S1 uses {', '.join(fmt(x) for x in offsets)}."
        )
    if spec.behavior == "D" and spec.sampling == "I" and not ngq:
        initialization += (
            " The Gaussian auxiliary update in Step 08 matches the first two conditional moments. "
            "In cells with a zero-reward atom, Step 10 uses the sampled reward to separate paths "
            "that have only seen zero rewards from paths that have seen a nonzero reward. "
            "The solver carries the two masses and their moments separately."
        )
    if spec.sampling == "T":
        initialization += (
            " Each microscopic replica uses one rollout of B transitions per update "
            "(CUDA paths = 1, horizon = B). The R replicas evolve independently. "
            "Their average estimates the observables after the update."
        )
    if ngq and spec.behavior == "D":
        initialization += (
            " Each particle carries its own state into the next batch. Trace norm averages the absolute trace."
            if spec.sampling == "M" else
            " Each rollout starts from a fresh uniform state. Trace norm averages the within-rollout "
            "RMS of incoming traces. The terminal trace is recorded separately and enters the particle weights."
        )
        initialization += (
            " Dynamic M2 uses the first action of the next batch. Crossing one describes a single multiplier. "
            "A product over dependent steps requires its joint law."
        )
    def coverage(count, text):
        verb = "has" if count == 1 else "have"
        return f"{count} {verb} {text}"

    lines = [
        f"# {cid} macro and micro comparison",
        "",
        f"{route} Each condition uses R = {rows[0]['R_traj']} microscopic trajectories. "
        "S1 through S6 use N = 10000. S7 varies N." + initialization,
        "",
        f"Of {audit['conditions']} conditions, {coverage(audit['valid_conditions'], 'a paired checkpoint')} "
        f"and {coverage(audit['empty_windows'], 'none')}. The count with exactly one checkpoint is "
        f"{audit['single_checkpoint_conditions']}. Numerical failures affected {audit['numerical_failures']} "
        f"{'condition' if audit['numerical_failures'] == 1 else 'conditions'}.",
        "",
        "## How to read the errors",
        "",
        "- All percentages use the microscopic reference. Updates pair at the same positive outer step n and transition t = nB. "
        "The theoretical horizon includes equality. A pole, half-split discrepancy above 50%, or numerical failure excludes the event batch.",
        "- Dynamics and covariance errors average the relative L2 and Frobenius errors over eligible checkpoints. "
        "The parameter mean includes the fixed coordinate offsets. The charge comparison omits those offsets. "
        "Unmatched bases use state fields, identified in the space column.",
        "- The atlas shows actor-only variance. CL07 and CL09 plot the maximum over states of the variance of "
        "the target minus behavior mean, including their cross-covariance. The Gaussian pole test uses the "
        "corresponding conditional gap variance. The NGQ Gaussian reference crossing is diagnostic only.",
        "- In CL06 and CL15, gamma near 0.9345 solves gamma² E[rho²] = 1 for the initial trace law. "
        "The CSV records this moment at initialization as M2_mellin. Dynamic trace moments and Kesten roots "
        "apply only to trace updates. The moment pole has its own column.",
        "- CL16 compares matched Gram matrices at N = 16 and 128. The S1 width of 10000 uses different "
        "discount, initial gap and target width, so it stays in S1.",
        "- Target and behavior returns use a uniform initial state, 1000 rewards, discount 0.995 and no normalization. "
        "Their L2 errors use only the shared evaluation times in the window.",
        "- Spread is the maximum microscopic RMS distance from the mean divided by the norm of that mean over eligible checkpoints. "
        "It measures variation among trajectories. Noise measures the discrepancy between the two covariance matrices.",
        "- A missing positive update or a zero reference norm gives n/a. The checkpoint count excludes initialization. "
        "A single checkpoint cannot establish long-run agreement.",
        "",
        "## Suite medians in percent",
        "",
        "Parentheses give the number of measured conditions for each median.",
        "",
        "| Suite | Total | Dynamics | Charge | Noise | Target return | Behavior return |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    metrics = ("pre_Tmax_dyn_l2_err_pct", "pre_Tmax_charge_dyn_l2_err_pct", "pre_Tmax_noise_frob_err_pct",
               "return_pi_curve_l2_err_pct", "return_mu_curve_l2_err_pct")
    lines.append(f"| All conditions | {len(rows)} | " + " | ".join(stats(rows, k) for k in metrics) + " |")
    for suite in summary["suite_summaries"]:
        sub = [r for r in rows if r["suite_id"] == suite["suite_id"]]
        values = " | ".join(stats(sub, k) for k in metrics)
        lines.append(f"| {suite['title']} | {len(sub)} | {values} |")
    lines += ["", "## Paired measurements by condition", "",
              f"[Atlas]({cid}_all_conditions_atlas.png) · [All observables and event times]({cid}_grid_all_conditions_metrics.csv) "
              f"· [Contrast panels]({cid}_contrast_lines_panels.png)", "",
              "End gives the last eligible transition. The J pairs column counts paired return evaluations. "
              "Dynamics, charge, noise, both J errors and peak spread are percentages.",
              "",
              "| Condition | Space | N | B | delta_m | End | Checks | J pairs | Window | Dynamics | Charge | Noise | J target | J behavior | Peak spread |",
              "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for row in rows:
        values = " | ".join(fmt(row[k]) for k in (*metrics, "max_valid_micro_spread_pct"))
        lines.append(f"| `{row['cell_id']}` | {row['metric_space']} | {row['N_dim']} | {row['batch_B']} | "
                     f"{fmt(row['delta_m'])} | {row['valid_window_end_t']} | {row['valid_checkpoint_count']} | {row['valid_return_count']} | "
                     f"{row['valid_window_reason'].replace('_', ' ')} | {values} |")
    return "\n".join(lines) + "\n"
