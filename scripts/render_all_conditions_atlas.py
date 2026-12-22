#!/usr/bin/env python3
"""
Render all-condition comparison figures (Macro DMFT vs 10k-trajectory Micro MC) for certified examples.

For each configuration, reads
    examples/<Vxxxx>_*/04_compute_and_curves/results/<Vxxxx>_macro_micro_averaged_curves.json.gz
and writes
    results/<Vxxxx>_all_conditions_atlas.png         one panel per condition (104 panels, compact overview)
    results/suite_figures/<Vxxxx>_S<k>_<name>.png    seven per-suite figures (one 7-metric block per condition)

Seven observables are drawn for every condition (solid = micro average, dashed = macro DMFT):
    E[||w_t||_2], sqrt(E[||w_t||_2^2]), E[||theta_t^pi||_2], sqrt(E[||theta_t^pi||_2^2]),
    J(pi_t), J(mu_t), max_s Var[m_pi,t(s)].
In the atlas the seven curves share one axis after scaling each observable by the range of its micro
curve over the valid window; per-suite figures give each observable its own axis in physical units.

Shading marks t > T_max, colored by its origin:
    gray : finite-ensemble quenched Cramer horizon T_max(R) = ln R / I(v_2) of a supercritical emphatic
           trace (theorem-backed; micro averages beyond it are not reproducible across ensembles).
    pink : Gaussian second-moment pole of the behavior importance weight (dynamic pole crossing, or
           innate pole sigma_pi^2 >= 2 sigma_mu^2 with T_max = 0); beyond it the importance-weighted
           update has unbounded variance and the closed Gaussian prediction diverges.

Usage:
    python3 scripts/render_all_conditions_atlas.py                       # atlas + suite figures, all configs
    python3 scripts/render_all_conditions_atlas.py V0032 V0097 --what suites
"""
from __future__ import annotations

import argparse
import gzip
import io
import json
import math
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = REPO_ROOT / "examples"

SUITE_ORDER = [
    ("S1_EnvFeature_4x4", "S1  Environment x Feature Family (4 x 4)"),
    ("S2_CrossEnv_TriadArchetypes_4x5", "S2  Environment x Deadly-Triad Archetype (4 x 5)"),
    ("S3_CrossFeature_PhaseBoundary_4x3", "S3  Feature Family Across the C2 Phase Boundary in E2 (4 x 3)"),
    ("S4_Gamma_And_Batch_Sweeps", "S4  Discount gamma Sweep (8) + Batch Size B Sweep (6)"),
    ("S5_BehaviorMismatch_Mean_And_Sigma", "S5  Behavior Mean Gap delta_m Sweep (7) + sigma_pi Sweep (9)"),
    ("S6_StepSize_And_Timescale_Imbalance", "S6  Actor/Critic Step-Size Ratio (7) + Joint Learning Rate (5)"),
    ("S7_LowDim_Scaling_And_RankCollapse", "S7  Finite-Width N Scaling (7) + Underparameterized Rank Collapse (7)"),
]
SUITE_SLUG = {
    "S1_EnvFeature_4x4": "S1_env_x_feature",
    "S2_CrossEnv_TriadArchetypes_4x5": "S2_env_x_triad_archetype",
    "S3_CrossFeature_PhaseBoundary_4x3": "S3_feature_x_phase_boundary",
    "S4_Gamma_And_Batch_Sweeps": "S4_gamma_and_batch",
    "S5_BehaviorMismatch_Mean_And_Sigma": "S5_behavior_mismatch",
    "S6_StepSize_And_Timescale_Imbalance": "S6_step_size_and_timescale",
    "S7_LowDim_Scaling_And_RankCollapse": "S7_finite_width_and_rank",
}
SUITE_ROW_TITLES = {
    "GAM": "discount gamma sweep", "BAT": "batch size B sweep",
    "DM": "behavior mean gap delta_m sweep", "SIG": "target policy width sigma_pi sweep",
    "TS": "actor/critic step-size ratio sweep", "LR": "joint learning-rate sweep",
    "INF": "finite-width N scaling", "RNK": "underparameterized rank collapse (N <= S)",
}
# (curve key, short label, legend label, color)
METRICS: List[Tuple[str, str, str, str]] = [
    ("w_norm", "E||w||", "Critic norm E[||w_t||]", "#1f4e9c"),
    ("w_rms", "RMS w", "Critic RMS sqrt(E[||w_t||^2])", "#3fa7d6"),
    ("theta_norm", "E||th||", "Actor norm E[||theta_t^pi||]", "#c0392b"),
    ("theta_rms", "RMS th", "Actor RMS sqrt(E[||theta_t^pi||^2])", "#e67e22"),
    ("return_pi", "J(pi)", "Target return J(pi_t)", "#1e8449"),
    ("return_mu", "J(mu)", "Behavior return J(mu_t)", "#9ccc3c"),
    ("max_vs", "maxVar", "Max policy variance max_s Var[m_pi(s)]", "#8e44ad"),
]
SHADE = {
    "horizon": ("#9a9a9a", 0.20, "Gray: t > T_max(R), quenched Cramer horizon (micro not reproducible)"),
    "pole": ("#f06292", 0.17, "Pink: t > T_max, Gaussian second-moment pole of rho (unbounded update variance)"),
}
NCOLS_ATLAS = 8


def _num(v: Any) -> Optional[float]:
    if isinstance(v, (int, float)) and math.isfinite(float(v)):
        return float(v)
    return None


def _fmt_pct(v: Any) -> str:
    x = _num(v)
    if x is None:
        return "n/a"
    if x >= 100.0:
        return f"{x:.0f}%"
    if x >= 10.0:
        return f"{x:.1f}%"
    return f"{x:.2f}%"


def _series(curve: List[Dict[str, Any]], key: str):
    ts, ys = [], []
    for p in curve:
        y, t = _num(p.get(key)), _num(p.get("t"))
        if y is None or t is None:
            continue
        if key.startswith("return") and p.get("return_evaluated") is False:
            continue
        ts.append(t)
        ys.append(y)
    if key.startswith("return") and len(ys) > 2:
        # Returns are re-evaluated on a stride and held in between; keep only the evaluation points.
        keep_t, keep_y = [ts[0]], [ys[0]]
        for t, y in zip(ts[1:], ys[1:]):
            if y != keep_y[-1]:
                keep_t.append(t)
                keep_y.append(y)
        if keep_t[-1] != ts[-1]:
            keep_t.append(ts[-1])
            keep_y.append(ys[-1])
        ts, ys = keep_t, keep_y
    return ts, ys


def shade_info(meta: Dict[str, Any]) -> Optional[Tuple[str, float]]:
    """Return (kind, T_max) for conditions with T_max < 1000, else None."""
    t_max = _num(meta.get("theoretical_T_max"))
    if t_max is None or t_max >= 1000.0:
        return None
    if meta.get("innate_gauss_pole"):
        return ("pole", max(t_max, 0.0))
    if meta.get("c2_satisfied_at_origin") is False:
        return ("horizon", max(t_max, 0.0))
    return ("pole", max(t_max, 0.0))


def _cell_label(meta: Dict[str, Any]) -> str:
    cid = str(meta.get("cell_id", "?"))
    parts = cid.split("_", 2)
    tag = parts[-1] if len(parts) == 3 else cid
    if str(meta.get("suite_id", "")).startswith("S7"):
        tag += f"  (N={meta.get('N_dim')})"
    return tag


def _cell_subtitle(meta: Dict[str, Any]) -> str:
    g, dm, sp = _num(meta.get("gamma")), _num(meta.get("delta_m")), _num(meta.get("sigma_pi"))
    b, ew, ep = meta.get("batch_B"), _num(meta.get("eta_w")), _num(meta.get("eta_pi"))
    bits = [f"{meta.get('env')}/{meta.get('feature')}"]
    if g is not None:
        bits.append(f"g={g:g}")
    if dm is not None:
        bits.append(f"dm={dm:g}")
    if sp is not None:
        bits.append(f"sp={sp:g}")
    if b is not None:
        bits.append(f"B={b}")
    if ew is not None and ep is not None and str(meta.get("suite_id", "")).startswith(("S2", "S6")):
        bits.append(f"lr={ew:g}/{ep:g}")
    return " ".join(bits)


def _err_pair(meta: Dict[str, Any], pre_key: str, field_key: str) -> str:
    v = _num(meta.get(pre_key))
    if v is not None:
        return _fmt_pct(v)
    w = _num(meta.get(field_key))
    return f"{_fmt_pct(w)}*" if w is not None else "n/a"


def _footer(meta: Dict[str, Any]) -> str:
    return (f"Dyn {_err_pair(meta, 'pre_Tmax_dyn_l2_err_pct', 'full_T1000_field_dyn_l2_err_pct')} | "
            f"Noise {_err_pair(meta, 'pre_Tmax_noise_frob_err_pct', 'full_T1000_field_noise_frob_err_pct')} | "
            f"Ret {_fmt_pct(meta.get('return_pi_curve_l2_err_pct'))}")


def _apply_shading(ax, sh: Optional[Tuple[str, float]], t_end: float, label: bool, fs: float) -> None:
    if sh is None or sh[1] >= t_end:
        return
    kind, t_max = sh
    col, alpha, _ = SHADE[kind]
    ax.axvspan(t_max, t_end, color=col, alpha=alpha, lw=0)
    ax.axvline(t_max, color="#555555" if kind == "horizon" else "#c2185b", lw=0.8, ls=":")
    if label:
        ax.text(t_max, 0.97, " T_max", transform=ax.get_xaxis_transform(), fontsize=fs, va="top",
                color="#333333" if kind == "horizon" else "#ad1457")


def _valid_mask_limit(sh: Optional[Tuple[str, float]]) -> float:
    if sh is None or sh[1] <= 0.0:
        return 1e12
    return sh[1]


def _scale_ref(t1: List[float], y1: List[float], t2: List[float], y2: List[float],
               sh: Optional[Tuple[str, float]]) -> Tuple[float, float]:
    """Scaling reference for the atlas: the smooth curve that defines the observable's range.
    No horizon or pole: micro curve. Quenched horizon: macro curve (micro jumps beyond T_max are clipped).
    Gaussian pole: micro curve (macro divergence beyond T_max is clipped)."""
    ref = y2 if (sh is not None and sh[0] == "horizon" and y2) else y1
    if not ref:
        return 0.0, 1.0
    lo, hi = min(ref), max(ref)
    den = max(hi - lo, 0.05 * max(abs(hi), abs(lo)), 1e-12)
    return lo, den


# ----------------------------------------------------------------------------- atlas (compact overview)

def _draw_atlas_panel(ax, entry: Dict[str, Any]) -> None:
    meta = entry["meta"]
    mic = entry.get("micro_averaged_curve") or []
    mac = entry.get("macro_dmft_curve") or []
    sh = shade_info(meta)
    t_end = 1.0
    for key, _short, _lab, col in METRICS:
        t1, y1 = _series(mic, key)
        t2, y2 = _series(mac, key)
        if not t1:
            continue
        lo, den = _scale_ref(t1, y1, t2, y2, sh)
        ax.plot(t1, [(y - lo) / den for y in y1], color=col, lw=0.95)
        if t2:
            ax.plot(t2, [(y - lo) / den for y in y2], color=col, lw=0.9, ls="--")
        t_end = max([t_end] + t1 + t2)
    ax.set_xlim(0.0, t_end)
    ax.set_ylim(-0.12, 1.32)
    _apply_shading(ax, sh, t_end, label=True, fs=5.2)
    ax.tick_params(axis="both", labelsize=5.4, pad=1)
    ax.set_yticks([0.0, 0.5, 1.0])
    ax.grid(True, alpha=0.25, lw=0.5)
    ax.set_title(f"{_cell_label(meta)}\n{_cell_subtitle(meta)}", fontsize=5.8, pad=2.0, linespacing=1.05)
    ax.text(0.5, -0.24, _footer(meta), transform=ax.transAxes, ha="center", va="top", fontsize=5.8, color="#222222")


def _legend_handles(payload: Dict[str, Any]):
    from matplotlib.lines import Line2D
    from matplotlib.patches import Patch

    handles = [Line2D([], [], color=col, lw=1.8, label=lab) for _k, _s, lab, col in METRICS]
    handles += [
        Line2D([], [], color="#333333", lw=1.4, label="Solid: 10k-trajectory Micro MC"),
        Line2D([], [], color="#333333", lw=1.4, ls="--", label="Dashed: Macro DMFT"),
    ]
    kinds = {shade_info(e["meta"])[0] for e in payload.values() if shade_info(e["meta"]) is not None}
    for kind in ("horizon", "pole"):
        if kind in kinds:
            col, alpha, lab = SHADE[kind]
            handles.append(Patch(facecolor=col, alpha=min(1.0, alpha * 1.8), label=lab))
    return handles


def _save_quantized(fig, out: Path, dpi: int) -> Tuple[int, Tuple[int, int]]:
    import matplotlib.pyplot as plt
    from PIL import Image

    buf = io.BytesIO()
    fig.savefig(buf, dpi=dpi, format="png", bbox_inches="tight", pad_inches=0.15)
    plt.close(fig)
    buf.seek(0)
    img = Image.open(buf).convert("RGB")
    img.quantize(colors=160, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE).save(
        out, format="PNG", optimize=True)
    return out.stat().st_size, img.size


def _load(ex_dir: Path) -> Tuple[str, Path, Optional[Dict[str, Any]]]:
    cid = ex_dir.name.split("_", 1)[0]
    res_dir = ex_dir / "04_compute_and_curves" / "results"
    gz = res_dir / f"{cid}_macro_micro_averaged_curves.json.gz"
    if not gz.exists():
        return cid, res_dir, None
    with gzip.open(gz, "rt", encoding="utf-8") as fh:
        return cid, res_dir, json.load(fh)


def _route_txt(ex_dir: Path) -> str:
    return "11-Step Non-Gaussian Quenched DMFT" if "NonGaussian" in ex_dir.name else "10-Step Closed Gaussian DMFT"


def render_atlas(ex_dir: Path, dpi: int = 105) -> Dict[str, Any]:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    cid, res_dir, payload = _load(ex_dir)
    if payload is None:
        return {"config_id": cid, "ok": False, "reason": "missing curve archive"}
    by_suite: Dict[str, List[Dict[str, Any]]] = {}
    for entry in payload.values():
        by_suite.setdefault(entry["meta"].get("suite_id", "UNKNOWN"), []).append(entry)
    suites = [(sid, title) for sid, title in SUITE_ORDER if sid in by_suite]
    rows_per = [max(1, math.ceil(len(by_suite[sid]) / NCOLS_ATLAS)) for sid, _ in suites]

    panel_w, panel_h, head_h, top_h = 2.45, 1.85, 0.42, 1.55
    fig_h = sum(r * panel_h + head_h for r in rows_per) + top_h
    fig = plt.figure(figsize=(NCOLS_ATLAS * panel_w, fig_h))
    all_sf = fig.subfigures(len(suites) + 1, 1, height_ratios=[top_h] + [r * panel_h + head_h for r in rows_per],
                            hspace=0.0)
    top_sf, subfigs = all_sf[0], list(all_sf[1:])
    n_cells = 0
    for sf, (sid, title), nrows in zip(subfigs, suites, rows_per):
        cells = by_suite[sid]
        sf.suptitle(f"{title}   [{len(cells)} conditions]", fontsize=10.5, fontweight="bold", x=0.01, ha="left", y=0.995)
        axes = sf.subplots(nrows, NCOLS_ATLAS, squeeze=False)
        sf.subplots_adjust(left=0.02, right=0.99, top=1.0 - head_h / (nrows * panel_h + head_h) - 0.045,
                           bottom=0.13 / nrows + 0.04, wspace=0.22, hspace=0.95)
        flat = list(axes.flatten())
        for ax, entry in zip(flat, cells):
            _draw_atlas_panel(ax, entry)
            n_cells += 1
        for ax in flat[len(cells):]:
            ax.axis("off")

    top_sf.text(0.5, 0.95, f"{cid}: All {n_cells} Experimental Conditions, Macro DMFT vs 10k-Trajectory Micro MC "
                f"({_route_txt(ex_dir)})", ha="center", va="top", fontsize=13, fontweight="bold")
    top_sf.text(0.5, 0.74, "Seven observables per panel, each scaled to [0, 1] by its own range (micro curve; macro curve "
                "for quenched-horizon conditions); values above 1.3 are clipped. x-axis: transition step t. Footer: "
                "dynamics L2 / noise-covariance Frobenius / return L2 relative errors over t <= T_max "
                "(* = full-horizon field metric when T_max = 0).", ha="center", va="top", fontsize=8.6, wrap=True)
    top_sf.legend(handles=_legend_handles(payload), loc="lower center", ncol=6, fontsize=8.0, frameon=False,
                  bbox_to_anchor=(0.5, 0.0))
    out = res_dir / f"{cid}_all_conditions_atlas.png"
    nbytes, px = _save_quantized(fig, out, dpi)
    return {"config_id": cid, "ok": True, "cells": n_cells, "path": str(out), "bytes": nbytes, "px": px}


# ----------------------------------------------------------------------------- per-suite figures

def _suite_rows(cells: List[Dict[str, Any]]) -> List[List[Dict[str, Any]]]:
    groups: Dict[str, List[Dict[str, Any]]] = {}
    for e in cells:
        groups.setdefault(str(e["meta"]["cell_id"]).split("_")[1], []).append(e)
    if len(groups) > 1:
        return list(groups.values())
    return [cells[i:i + 4] for i in range(0, len(cells), 4)]


def _draw_metric_block(fig, spec, entry: Dict[str, Any]) -> None:
    """One condition: a 4 x 2 block, seven metric axes in physical units + one error box."""
    meta = entry["meta"]
    mic = entry.get("micro_averaged_curve") or []
    mac = entry.get("macro_dmft_curve") or []
    sh = shade_info(meta)
    t_lim = _valid_mask_limit(sh)
    inner = spec.subgridspec(4, 2, hspace=0.12, wspace=0.30)
    t_end = max([1.0] + [_num(p.get("t")) or 0.0 for p in mic])
    first_ax = None
    for i, (key, short, _lab, col) in enumerate(METRICS):
        ax = fig.add_subplot(inner[i // 2, i % 2], sharex=first_ax) if first_ax else fig.add_subplot(inner[0, 0])
        first_ax = first_ax or ax
        t1, y1 = _series(mic, key)
        t2, y2 = _series(mac, key)
        ax.plot(t1, y1, color=col, lw=1.25)
        if t2:
            ax.plot(t2, y2, color=col, lw=1.15, ls="--")
        vals = list(y1) + [y for t, y in zip(t2, y2) if t <= t_lim]
        if vals:
            lo, hi = min(vals), max(vals)
            pad = max(hi - lo, 0.02 * max(abs(hi), abs(lo)), 1e-9) * 0.10
            ax.set_ylim(lo - pad, hi + pad)
        ax.set_xlim(0.0, t_end)
        _apply_shading(ax, sh, t_end, label=(i == 0), fs=5.6)
        ax.text(0.03, 0.93, short, transform=ax.transAxes, fontsize=6.3, color=col, va="top", fontweight="bold")
        ax.tick_params(axis="both", labelsize=5.2, pad=1)
        ax.yaxis.get_offset_text().set_fontsize(5)
        ax.grid(True, alpha=0.25, lw=0.45)
        if i // 2 < 3 and not (i == 5):
            ax.tick_params(labelbottom=False)
        if i == 0:
            ax.set_title(f"{_cell_label(meta)}\n{_cell_subtitle(meta)}", fontsize=7.3, pad=3.0, linespacing=1.1,
                         loc="left", x=0.0)
    box = fig.add_subplot(inner[3, 1])
    box.axis("off")
    lines = [
        f"Dyn L2    {_err_pair(meta, 'pre_Tmax_dyn_l2_err_pct', 'full_T1000_field_dyn_l2_err_pct')}",
        f"Noise Fro {_err_pair(meta, 'pre_Tmax_noise_frob_err_pct', 'full_T1000_field_noise_frob_err_pct')}",
        f"Return    {_fmt_pct(meta.get('return_pi_curve_l2_err_pct'))}",
    ]
    if sh is not None:
        lines.append(f"T_max     {sh[1]:g} ({'horizon' if sh[0] == 'horizon' else 'pole'})")
    box.text(0.04, 0.92, "\n".join(lines), transform=box.transAxes, fontsize=6.4, va="top", family="monospace",
             color="#222222")


def render_suite_figures(ex_dir: Path, dpi: int = 110) -> Dict[str, Any]:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    cid, res_dir, payload = _load(ex_dir)
    if payload is None:
        return {"config_id": cid, "ok": False, "reason": "missing curve archive"}
    out_dir = res_dir / "suite_figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    by_suite: Dict[str, List[Dict[str, Any]]] = {}
    for entry in payload.values():
        by_suite.setdefault(entry["meta"].get("suite_id", "UNKNOWN"), []).append(entry)

    written, total_bytes, n_cells = [], 0, 0
    for sid, title in SUITE_ORDER:
        cells = by_suite.get(sid)
        if not cells:
            continue
        rows = _suite_rows(cells)
        ncols = max(len(r) for r in rows)
        cell_w, cell_h = 3.55, 4.05
        left_in, right_in, top_in, bottom_in = 0.75, 0.15, 2.0, 0.3
        fig_w = max(ncols * cell_w + left_in + right_in, 14.5)
        fig_h = len(rows) * cell_h + top_in + bottom_in
        fig = plt.figure(figsize=(fig_w, fig_h))
        gs = fig.add_gridspec(len(rows), ncols, left=left_in / fig_w, right=1.0 - right_in / fig_w,
                              top=1.0 - top_in / fig_h, bottom=bottom_in / fig_h, hspace=0.34, wspace=0.16)
        for r_i, row in enumerate(rows):
            for c_i, entry in enumerate(row):
                _draw_metric_block(fig, gs[r_i, c_i], entry)
                n_cells += 1
            tok = str(row[0]["meta"]["cell_id"]).split("_")[1]
            if tok in SUITE_ROW_TITLES:
                bb = gs[r_i, 0].get_position(fig)
                fig.text(0.16 / fig_w, 0.5 * (bb.y0 + bb.y1), SUITE_ROW_TITLES[tok], fontsize=9.5,
                         style="italic", color="#333333", ha="left", va="center", rotation=90)
        sub_payload = {e["meta"]["cell_id"]: e for e in cells}
        fig.text(0.5, 1.0 - 0.15 / fig_h, f"{cid} | {title}  [{len(cells)} conditions]",
                 ha="center", va="top", fontsize=14, fontweight="bold")
        fig.text(0.5, 1.0 - 0.52 / fig_h,
                 f"{_route_txt(ex_dir)} vs 10k-trajectory Micro MC. Each condition: seven observables in physical "
                 f"units (x-axis: transition step t) and its relative errors over the valid window t <= T_max.",
                 ha="center", va="top", fontsize=9.2)
        fig.legend(handles=_legend_handles(sub_payload), loc="upper center", ncol=5, fontsize=8.4, frameon=False,
                   bbox_to_anchor=(0.5, 1.0 - 0.78 / fig_h))
        out = out_dir / f"{cid}_{SUITE_SLUG.get(sid, sid)}.png"
        nbytes, _px = _save_quantized(fig, out, dpi)
        written.append(str(out))
        total_bytes += nbytes
    return {"config_id": cid, "ok": True, "cells": n_cells, "path": str(out_dir), "bytes": total_bytes,
            "files": written}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("configs", nargs="*", help="Optional config IDs (e.g. V0032 V0097)")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--what", choices=["atlas", "suites", "both"], default="both",
                    help="atlas = one 104-panel overview per config; suites = seven per-suite figures per config")
    args = ap.parse_args()

    ex_dirs = sorted(d for d in EXAMPLES.glob("V0*_*") if d.is_dir())
    if args.configs:
        want = {c.upper() for c in args.configs}
        ex_dirs = [d for d in ex_dirs if d.name.split("_", 1)[0] in want]
    if not ex_dirs:
        print("No matching example directories.")
        return 1

    jobs = []
    if args.what in ("atlas", "both"):
        jobs += [(render_atlas, d) for d in ex_dirs]
    if args.what in ("suites", "both"):
        jobs += [(render_suite_figures, d) for d in ex_dirs]
    results: List[Dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=max(1, args.workers)) as pool:
        futs = {pool.submit(fn, d): fn.__name__ for fn, d in jobs}
        for fut in as_completed(futs):
            r = fut.result()
            r["kind"] = futs[fut]
            results.append(r)
            if not r["ok"]:
                print(f"[SKIP] {r['config_id']}: {r['reason']}", flush=True)
            elif r["kind"] == "render_atlas":
                print(f"[OK] {r['config_id']}: atlas {r['cells']} conditions ({r['bytes'] / 1024:.0f} KB, "
                      f"{r['px'][0]}x{r['px'][1]})", flush=True)
            else:
                print(f"[OK] {r['config_id']}: {len(r['files'])} suite figures ({r['bytes'] / 1024:.0f} KB)", flush=True)

    ok = [r for r in results if r["ok"]]
    for kind in ("render_atlas", "render_suite_figures"):
        sub = [r for r in ok if r["kind"] == kind]
        if sub:
            bad = [r["config_id"] for r in sub if r["cells"] != 104]
            print(f"\n{kind}: {len(sub)} configs | total {sum(r['bytes'] for r in sub) / 2**20:.1f} MB | "
                  f"configs with != 104 conditions: {bad or 'none'}")
    return 0 if len(ok) == len(results) else 2


if __name__ == "__main__":
    sys.exit(main())
