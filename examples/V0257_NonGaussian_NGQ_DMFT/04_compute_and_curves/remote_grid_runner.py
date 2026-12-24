#!/usr/bin/env python3
"""Run the reviewed micro and macro implementations on the same benchmark grid.

The default full run computes both arms and their common checkpoints. The optional
cache modes support a separately approved refresh. Defer rendering to the
collecting host with --defer-plots when the GPU node lacks Matplotlib.
"""
from __future__ import annotations

import os
import sys

# Cap OpenMP / MKL / OpenBLAS threads BEFORE importing torch to prevent 208-core thread explosion
_TORCH_THREADS = max(1, int(os.environ.get("DMFT_TORCH_THREADS", "6")))
for _thr_var in (
    "OMP_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_thr_var, str(_TORCH_THREADS))

import argparse
import csv
import gzip
import hashlib
import inspect
import json
import math
import signal
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Sequence, Tuple

import torch

torch.set_num_threads(_TORCH_THREADS)

# PyTorch 1.12 on older CUDA nodes predates the weights_only keyword.
_LOAD_OPTIONS = {"weights_only": False} if "weights_only" in inspect.signature(torch.load).parameters else {}

S = 128
_MICRO_MOD: Any = None
_MACRO_MOD: Any = None


def _configure_cuda_allocator(fraction: float, workers: int) -> Optional[float]:
    """Share one device budget among the active workers. Never retry at lower precision."""
    if not 0 < fraction <= 1 or workers < 1:
        raise ValueError("CUDA memory fraction must be in (0, 1] and worker count positive")
    if not torch.cuda.is_available():
        return None
    limit = fraction / workers
    try:
        torch.cuda.set_per_process_memory_fraction(limit, device=0)
    except (AttributeError, NotImplementedError, RuntimeError) as exc:
        if not isinstance(exc, (AttributeError, NotImplementedError)) and not any(
            msg in str(exc).lower() for msg in ("not supported", "not implemented", "unsupported")
        ):
            raise
        print(f"[WARN] CUDA allocator cannot enforce a per-process memory fraction ({exc})",
              file=sys.stderr, flush=True)
        return None
    return limit


def _get_micro_mod() -> Any:
    global _MICRO_MOD
    if _MICRO_MOD is None:
        import micro_mc_impl as _m
        _MICRO_MOD = _m
    return _MICRO_MOD


def _get_macro_mod() -> Any:
    global _MACRO_MOD
    if _MACRO_MOD is None:
        import macro_dmft_impl as _d
        _MACRO_MOD = _d
    return _MACRO_MOD


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _exec_micro_cell(c_idx: int, cell: Dict[str, Any], master_seed: int, device_str: str) -> Dict[str, Any]:
    mic_mod = _get_micro_mod()
    return mic_mod.run_micro_mc_condition(
        env_name=cell["env"],
        feat_kind=cell["feature"],
        N_dim=int(cell["N_dim"]),
        R_traj=int(cell["R_traj"]),
        T_horizon=int(cell["T_horizon"]),
        batch_B=cell["batch_B"],
        gamma=cell["gamma"],
        delta_m=cell["delta_m"],
        sigma_pi=cell["sigma_pi"],
        sigma_mu=cell["sigma_mu"],
        eta_w=cell["eta_w"],
        eta_pi=cell["eta_pi"],
        eta_y=cell["eta_y"],
        eta_f=cell["eta_f"],
        eta_mu_track=cell["eta_mu_track"],
        seed=master_seed + c_idx * 131,
        table_seed=cell["micro_table_seed"],
        device_str=device_str,
        verify_explicit_10k_projection=(c_idx == 0),
        verify_sampled_return=True,
    )


def _exec_macro_cell(c_idx: int, cell: Dict[str, Any], master_seed: int, device_str: str) -> Dict[str, Any]:
    mac_mod = _get_macro_mod()
    return mac_mod.run_macro_dmft_condition(
        env_name=cell["env"],
        feat_kind=cell["feature"],
        N_dim=int(cell["N_dim"]),
        R_traj=int(cell["R_traj"]),
        T_horizon=int(cell["T_horizon"]),
        batch_B=cell["batch_B"],
        gamma=cell["gamma"],
        delta_m=cell["delta_m"],
        sigma_pi=cell["sigma_pi"],
        sigma_mu=cell["sigma_mu"],
        eta_w=cell["eta_w"],
        eta_pi=cell["eta_pi"],
        eta_y=cell["eta_y"],
        eta_f=cell["eta_f"],
        eta_mu_track=cell["eta_mu_track"],
        Q_particles=int(cell["Q_particles"]),
        seed=master_seed + 500000 + c_idx * 131,
        table_seed=cell["macro_table_seed"],
        macro_kernel_mode=str(cell["macro_kernel_mode"]),
        device_str=device_str,
    )


def _exec_full_cell(
    c_idx: int,
    cell: Dict[str, Any],
    master_seed: int,
    device_str: str,
    macro_ckpt_dir: Optional[Path] = None,
) -> Tuple[Dict[str, Any], Dict[str, Any], float]:
    t0 = time.monotonic()
    mic_res = _exec_micro_cell(c_idx, cell, master_seed, device_str)
    mac_cached = _load_macro_cell_ckpt(macro_ckpt_dir, c_idx, cell["cell_id"])
    if mac_cached is not None:
        mac_res = mac_cached
    else:
        mac_res = _exec_macro_cell(c_idx, cell, master_seed, device_str)
        _save_macro_cell_ckpt(macro_ckpt_dir, c_idx, cell["cell_id"], mac_res)
    return mic_res, mac_res, round(time.monotonic() - t0, 3)


def _load_macro_cell_ckpt(
    ckpt_dir: Optional[Path], c_idx: int, cell_id: str
) -> Optional[Dict[str, Any]]:
    if ckpt_dir is None:
        return None
    fp = ckpt_dir / f"cell_{c_idx:04d}_{cell_id}.pt"
    if not fp.exists():
        return None
    try:
        obj = torch.load(fp, map_location="cpu", **_LOAD_OPTIONS)
        if isinstance(obj, dict) and "curve" in obj and "checkpoints" in obj:
            return obj
    except Exception:
        pass
    return None


def _save_macro_cell_ckpt(
    ckpt_dir: Optional[Path], c_idx: int, cell_id: str, mac_res: Dict[str, Any]
) -> None:
    if ckpt_dir is None:
        return
    try:
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        tmp_p = ckpt_dir / f".cell_{c_idx:04d}_{cell_id}.pt.tmp.{os.getpid()}"
        fin_p = ckpt_dir / f"cell_{c_idx:04d}_{cell_id}.pt"
        torch.save(mac_res, tmp_p)
        os.replace(tmp_p, fin_p)
    except Exception:
        pass


def _env_slug(env_name: str) -> str:
    if env_name == "E3+":
        return "E3p"
    if env_name == "E3-":
        return "E3m"
    return env_name


def expand_grid_cells(grid_cfg: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], List[Dict[str, Any]]]:
    """
    Expands either v2.0 `suites` (+ `contrast_lines`) or legacy v1.0 (`env_feature_matrix`
    + `deadly_triad_intensity_sweep`) into a flat, deterministic list of cell specs.
    Returns `(cells, suite_manifests, contrast_lines)`.
    """
    defaults = grid_cfg.get("global_defaults", {})
    def_T = int(defaults.get("horizon_T", 1000))
    def_N = int(defaults.get("feature_dim_N", 10000))
    def_R = int(defaults.get("num_trajectories_R", 10000))
    def_Q = int(defaults.get("quenched_particles_Q", 10000))
    def_ey = float(defaults.get("eta_y", 0.15))
    def_ef = float(defaults.get("eta_f", 0.08))
    def_emu = float(defaults.get("eta_mu_track", 0.10))
    def_kmode = str(defaults.get("macro_kernel_mode", "matched_gram"))
    def_mic_tseed = int(defaults.get("micro_table_seed", 0))
    def_mac_tseed = int(defaults.get("macro_table_seed", 0))

    contrast_lines: List[Dict[str, Any]] = list(grid_cfg.get("contrast_lines", []))
    cell_to_lines: Dict[str, List[str]] = {}
    for cl in contrast_lines:
        lid = str(cl["line_id"])
        for cid in cl.get("cell_ids", []):
            cell_to_lines.setdefault(str(cid), []).append(lid)

    def _make_cell(raw: Dict[str, Any], suite_id: str, suite_title: str) -> Dict[str, Any]:
        cid = str(raw["cell_id"])
        ew = float(raw["eta_w"])
        ep = float(raw["eta_pi"])
        return {
            "cell_id": cid,
            "suite_id": suite_id,
            "suite_title": suite_title,
            "grid_section": "EnvFeature_4x4" if suite_id == "S1_EnvFeature_4x4" else suite_id,
            "contrast_lines": cell_to_lines.get(cid, []),
            "env": str(raw["env"]),
            "feature": str(raw["feature"]),
            "T_horizon": int(raw.get("horizon_T", def_T)),
            "N_dim": int(raw.get("feature_dim_N", def_N)),
            "R_traj": int(raw.get("num_trajectories_R", def_R)),
            "Q_particles": int(raw.get("quenched_particles_Q", def_Q)),
            "gamma": float(raw["gamma"]),
            "delta_m": float(raw["delta_m"]),
            "sigma_pi": float(raw["sigma_pi"]),
            "sigma_mu": float(raw["sigma_mu"]),
            "batch_B": int(raw["batch_B"]),
            "eta_w": ew,
            "eta_pi": ep,
            "eta_y": float(raw.get("eta_y", def_ey)),
            "eta_f": float(raw.get("eta_f", def_ef)),
            "eta_mu_track": float(raw.get("eta_mu_track", def_emu)),
            "eta_ratio_pi_over_w": round(ep / max(ew, 1e-12), 4),
            "macro_kernel_mode": str(raw.get("macro_kernel_mode", def_kmode)),
            "micro_table_seed": int(raw.get("micro_table_seed", def_mic_tseed)),
            "macro_table_seed": int(raw.get("macro_table_seed", def_mac_tseed)),
            "timescale_stress": bool(raw.get("timescale_stress", False)),
            "axis_val": raw.get("axis_val"),
            "expected_regime": str(raw.get("expected_regime", "")),
        }

    cells: List[Dict[str, Any]] = []
    suite_manifests: List[Dict[str, Any]] = []

    if "suites" in grid_cfg:
        for s_obj in grid_cfg["suites"]:
            sid = str(s_obj["suite_id"])
            stitle = str(s_obj.get("title", sid))
            s_cells: List[Dict[str, Any]] = []

            if "matrix_expansion" in s_obj:
                mx = s_obj["matrix_expansion"]
                pref = str(mx.get("cell_id_prefix", sid))
                cp = dict(mx["control_params"])
                for env_name in mx["environments"]:
                    for feat_kind in mx["feature_families"]:
                        item = dict(cp)
                        item["cell_id"] = f"{pref}_{_env_slug(env_name)}_{feat_kind}"
                        item["env"] = env_name
                        item["feature"] = feat_kind
                        item["axis_val"] = f"{env_name}/{feat_kind}"
                        s_cells.append(_make_cell(item, sid, stitle))

            if "archetype_env_expansion" in s_obj:
                ax = s_obj["archetype_env_expansion"]
                feat_def = str(ax.get("feature", "G"))
                for arch in ax["archetypes"]:
                    aid = str(arch["arch_id"])
                    for env_name in ax["environments"]:
                        item = dict(arch)
                        item["cell_id"] = f"S2_ET_{aid}_{_env_slug(env_name)}"
                        item["env"] = env_name
                        item["feature"] = str(arch.get("feature", feat_def))
                        item["axis_val"] = f"{aid}:{env_name}"
                        s_cells.append(_make_cell(item, sid, stitle))

            if "phase_feature_expansion" in s_obj:
                px = s_obj["phase_feature_expansion"]
                env_def = str(px.get("env", "E2"))
                for ph in px["phases"]:
                    pid = str(ph["phase_id"])
                    for feat_kind in px["feature_families"]:
                        item = dict(ph)
                        item["cell_id"] = f"S3_FT_{pid}_{_env_slug(env_def)}_{feat_kind}"
                        item["env"] = env_def
                        item["feature"] = feat_kind
                        item["axis_val"] = f"{pid}:{feat_kind}"
                        s_cells.append(_make_cell(item, sid, stitle))

            for raw_c in s_obj.get("cells", []):
                s_cells.append(_make_cell(raw_c, sid, stitle))

            cells.extend(s_cells)
            suite_manifests.append({
                "suite_id": sid,
                "title": stitle,
                "cell_count": len(s_cells),
            })
    else:
        ef = grid_cfg.get("env_feature_matrix", {})
        if ef.get("enabled", True) and ef:
            cp = ef["control_params"]
            s_cells = []
            for env_name in ef["environments"]:
                for feat_kind in ef["feature_families"]:
                    item = dict(cp)
                    item["cell_id"] = f"EF_{env_name}_{feat_kind}"
                    item["env"] = env_name
                    item["feature"] = feat_kind
                    s_cells.append(_make_cell(item, "S1_EnvFeature_4x4", "4x4 Env-Feature Matrix"))
            cells.extend(s_cells)
            suite_manifests.append({"suite_id": "S1_EnvFeature_4x4", "title": "4x4 Env-Feature Matrix", "cell_count": len(s_cells)})

        dt_list = grid_cfg.get("deadly_triad_intensity_sweep", [])
        if dt_list:
            s_cells = [_make_cell(c, "DeadlyTriad_Sweep", "Deadly-Triad Intensity Sweep") for c in dt_list]
            cells.extend(s_cells)
            suite_manifests.append({"suite_id": "DeadlyTriad_Sweep", "title": "Deadly-Triad Intensity Sweep", "cell_count": len(s_cells)})

    if len({c["cell_id"] for c in cells}) != len(cells):
        raise ValueError("Duplicate grid cell ID")
    if any(c["batch_B"] <= 0 or c["T_horizon"] <= 0 or c["T_horizon"] % c["batch_B"] for c in cells):
        raise ValueError("The transition horizon must contain a whole number of positive batches")
    if int(defaults.get("return_eval_horizon", 1000)) != 1000:
        raise ValueError("Only the declared J1000 protocol is supported")
    return cells, suite_manifests, contrast_lines


def _fmt_pct(value: Optional[float]) -> str:
    return "n/a" if value is None else f"{value}%"


def _relative_pct(numerator: float, denominator: float) -> Optional[float]:
    if not (math.isfinite(numerator) and math.isfinite(denominator)):
        raise FloatingPointError("Nonfinite measurement")
    if denominator == 0.0:
        return None
    pct = (numerator / denominator) * 100.0
    if not math.isfinite(pct):
        raise FloatingPointError("Relative error exceeds FP64 range")
    return pct


def _norm_ratio(hi: float, lo: float, eps: float) -> float:
    """Evaluate (hi + eps)/(lo + eps) even when the numerator would overflow."""
    if not math.isfinite(hi + eps):
        hi, lo, eps = hi * 0.5, lo * 0.5, eps * 0.5
    ratio = (hi + eps) / (lo + eps)
    if not math.isfinite(ratio):
        raise FloatingPointError("Norm ratio exceeds FP64 range")
    return ratio


def _matrix_norm(a: torch.Tensor, left: Optional[torch.Tensor] = None,
                 right: Optional[torch.Tensor] = None) -> float:
    # Scale before squaring. A finite covariance can exceed sqrt(DBL_MAX).
    scale = float(a.abs().max().item())
    if not math.isfinite(scale):
        raise FloatingPointError("Invalid covariance")
    if scale == 0.0:
        return 0.0
    x = a / scale
    if left is None:
        return scale * float(torch.linalg.norm(x).item())
    squared = float(((left @ x) * (x @ right)).sum().item())
    if not math.isfinite(squared) or squared < -1e-9:
        raise FloatingPointError("Invalid Gram-Frobenius contraction")
    return scale * math.sqrt(max(0.0, squared))


def _offsets(ck: Dict[str, Any], delta_m: float) -> List[float]:
    offsets = {"eta": 1.0}
    if "theta_mu" in ck["sector_names"]:
        offsets.update(theta_pi=float(ck["alpha_pi_e0"]), theta_mu=delta_m * float(ck["alpha_mu"]))
    return [offsets.get(k, 0.0) for k in ck["sector_names"]]


def _state_norm(charges: torch.Tensor, offsets: Sequence[float],
                grams: Sequence[torch.Tensor]) -> float:
    # The first feature is identically one. For x = Phi^T c + a e_0,
    # ||x||^2 = c^T(K - 11^T)c + (sum(c) + a)^2.
    if charges.shape != (S * len(grams),) or len(grams) != len(offsets):
        raise ValueError("Mean and active-sector shapes disagree")
    terms = []
    for c, a, gram in zip(charges.split(S), offsets, grams):
        bulk = float((c @ (gram - 1.0) @ c).item())
        if math.isfinite(bulk):
            if bulk < -1e-10 * max(1.0, float(c.square().sum().item())):
                raise FloatingPointError("Invalid Gram mean norm")
            terms.extend((math.sqrt(max(0.0, bulk)), float(c.sum().item()) + a))
            continue
        # A finite difference of means can have a square outside FP64.
        # Retry only a failed quadratic. Scale by a power of two before squaring.
        peak = float(c.abs().max().item())
        if not math.isfinite(peak) or peak < 2.0:
            raise FloatingPointError("Invalid Gram mean norm")
        scale = math.ldexp(1.0, math.frexp(peak)[1] - 1)
        x = c / scale
        bulk = float((x @ (gram - 1.0) @ x).item())
        # ||x||² >= 1, so the relative tolerance dominates the absolute floor.
        if not math.isfinite(bulk) or bulk < -1e-10 * float(x.square().sum().item()):
            raise FloatingPointError("Invalid Gram mean norm")
        terms.extend((scale * math.sqrt(max(0.0, bulk)), scale * (float(x.sum().item()) + a / scale)))
    norm = math.hypot(*terms)
    if not math.isfinite(norm):
        raise FloatingPointError("Non-finite physical mean norm")
    return norm


def _checkpoint_metrics(
    mic: Dict[str, Any], mac: Dict[str, Any], delta_m: float, matched: bool,
    k_phi: torch.Tensor, k_psi: torch.Tensor,
) -> Dict[str, Any]:
    names, roles = tuple(mic["sector_names"]), tuple(mic["sector_gram_roles"])
    if (names != tuple(mac["sector_names"]) or roles != tuple(mac["sector_gram_roles"])
            or len(names) != len(roles) or set(roles) - {"phi", "psi"}):
        raise ValueError("Active sectors do not match")
    d = S * len(names)
    for ck in (mic, mac):
        if any(ck[key].shape != shape for key, shape in
               (("cbar", (d,)), ("ubar", (d,)), ("Vc", (d, d)), ("Vu", (d, d)))):
            raise ValueError("Checkpoint shape does not cover all active sectors")
    grams = [k_phi if role == "phi" else k_psi for role in roles]
    oi, om = _offsets(mic, delta_m), _offsets(mac, delta_m)
    di = [a - b for a, b in zip(om, oi)]
    zeros = [0.0] * len(names)

    def field_mean(ck: Dict[str, Any], offsets: Sequence[float]) -> torch.Tensor:
        return ck["ubar"] + ck["ubar"].new_tensor(offsets).repeat_interleave(S)

    ui, um = field_mean(mic, oi), field_mean(mac, om)
    field_num = _matrix_norm(um - ui)
    field_den = _matrix_norm(ui)
    field_noise_num = _matrix_norm(mac["Vu"] - mic["Vu"])
    field_noise_den = _matrix_norm(mic["Vu"])
    physical_mean = _state_norm(mic["cbar"], oi, grams)
    # The intrinsic RMS spread of individual trajectories is a separate physical observable.
    radii = []
    for i, gram in enumerate(grams):
        sl = slice(i*S, (i+1)*S)
        cov = mic["Vc"][sl, sl]
        scale = float(cov.abs().max().item())
        if scale:
            tr = float(((cov / scale) * gram).sum().item())
            if not math.isfinite(tr) or tr < -1e-9:
                raise FloatingPointError("Invalid physical covariance trace")
            radii.append(math.sqrt(scale) * math.sqrt(max(0, tr)))
    spread = math.hypot(*radii)
    if matched:
        dc = mac["cbar"] - mic["cbar"]
        dyn_num = _state_norm(dc, di, grams)
        dyn_den = physical_mean
        charge_num = _state_norm(dc, zeros, grams)
        charge_den = _state_norm(mic["cbar"], zeros, grams)
    else:
        dyn_num, dyn_den = field_num, field_den
        charge_num = _matrix_norm(mac["ubar"] - mic["ubar"])
        charge_den = _matrix_norm(mic["ubar"])

    blocks = {}
    key = "Vc" if matched else "Vu"
    for i, name in enumerate(names):
        for j, other in enumerate(names):
            idx = (slice(i*S, (i+1)*S), slice(j*S, (j+1)*S))
            weights = (grams[i], grams[j]) if matched else ()
            a, b = mic[key][idx], mac[key][idx]
            blocks[f"{name}/{other}"] = {
                "micro": _matrix_norm(a, *weights),
                "macro": _matrix_norm(b, *weights),
                "difference": _matrix_norm(b - a, *weights),
            }
    noise_num = math.hypot(*(b["difference"] for b in blocks.values()))
    noise_den = math.hypot(*(b["micro"] for b in blocks.values()))
    return {
        "micro_spread_rms": spread,
        "micro_mean_norm": physical_mean,
        "micro_spread_pct": _relative_pct(spread, physical_mean),
        "dyn_l2_err_pct": _relative_pct(dyn_num, dyn_den),
        "dyn_difference": dyn_num, "dyn_reference": dyn_den,
        "charge_dyn_l2_err_pct": _relative_pct(charge_num, charge_den),
        "charge_difference": charge_num, "charge_reference": charge_den,
        "noise_frob_err_pct": _relative_pct(noise_num, noise_den),
        "noise_difference": noise_num, "noise_reference": noise_den,
        "covariance_block_frobenius": blocks,
        "field_dyn_l2_err_pct": _relative_pct(field_num, field_den),
        "field_dyn_difference": field_num, "field_dyn_reference": field_den,
        "field_noise_frob_err_pct": _relative_pct(field_noise_num, field_noise_den),
        "field_noise_difference": field_noise_num, "field_noise_reference": field_noise_den,
    }


def _comparison_window(
    cell: Dict[str, Any], mic: Dict[str, Any], mac: Dict[str, Any],
) -> Tuple[int, int, str]:
    """Latest common and eligible transition indices. Crossings exclude the failing batch."""
    batch = int(cell["batch_B"])
    horizon = int(cell["T_horizon"])
    for arm in (mic, mac):
        curve = arm["curve"]
        if not curve or any((pt["n"], pt["t"]) != (n, n * batch) for n, pt in enumerate(curve)):
            raise ValueError("Nonconsecutive or mismatched (n,t) in curve")
        if curve[-1]["t"] > horizon or set(arm["checkpoints"]) - set(range(len(curve))):
            raise ValueError("Checkpoint outside observed curve")
    last_common = min(mic["curve"][-1]["t"], mac["curve"][-1]["t"])
    bounds = []
    if mac["theory_c2"].get("innate_gauss_pole"):
        bounds.append((0, 0.0, "innate_pole"))
    for value, label in (
        (mac.get("macro_pole_cross_t"), "gaussian_pole"),
        (mic.get("numerical_overflow_t"), "micro_numerical_failure"),
        (mac.get("numerical_overflow_t"), "macro_numerical_failure"),
        (mic.get("empirical_breakdown_t"), "micro_half_split"),
        (mac.get("split_unstable_t"), "macro_half_split"),
    ):
        if value is not None:
            if not math.isfinite(value) or value < 0:
                raise ValueError(f"Invalid cutoff {label}")
            bounds.append((max(0, math.ceil(value / batch) - 1) * batch, value, label))
    t_max = mac["theoretical_T_max"]
    if t_max is not None and (not math.isfinite(t_max) or t_max < 0):
        raise ValueError("Invalid theoretical horizon")
    if t_max is not None and t_max < horizon:
        bounds.append((math.floor(t_max / batch) * batch, t_max, "theoretical_horizon"))
    bounds.append((last_common, math.inf, "complete" if last_common == horizon else "truncated"))
    end, _, reason = min(bounds, key=lambda pair: pair[:2])
    return last_common, end, reason


def curve_l2_rel_err_pct(
    mic_curve: List[Dict[str, Any]], mac_curve: List[Dict[str, Any]], key: str, max_t: Optional[float] = None
) -> Optional[float]:
    mac_by_n = {pt["n"]: pt for pt in mac_curve}
    pairs = []
    for mpt in mic_curve:
        n = mpt["n"]
        if n == 0 or n not in mac_by_n:
            continue
        if max_t is not None and mpt["t"] > max_t:
            continue
        other = mac_by_n[n]
        if other["t"] != mpt["t"]:
            raise ValueError("Mismatched transition times")
        if key.startswith("return_") and not all(pt.get("return_evaluated", True) for pt in (mpt, other)):
            continue
        a, b = mpt.get(key), other.get(key)
        if a is None and b is None:
            continue
        if not all(isinstance(v, (float, int)) and math.isfinite(v) for v in (a, b)):
            raise ValueError(f"Missing or nonfinite paired observable {key} at n={n}")
        pairs.append((float(a), float(b)))
    if not pairs:
        return None
    return _relative_pct(math.hypot(*(b - a for a, b in pairs)), math.hypot(*(a for a, _ in pairs)))


def _compute_dynamic_m2_crossing(
    theory_c2: Dict[str, Any],
    mac_res: Dict[str, Any],
) -> Tuple[Optional[float], Optional[int]]:
    """
    At checkpoint n, evaluate E[(gamma rho)^2] for the first action of the next
    batch. M uses each particle's carried state. T averages over a fresh initial
    state. Crossing one is a single-action diagnostic. The moment of a product
    of dependent multipliers requires a separate calculation.
    """
    mac_mod = _get_macro_mod()
    has_trace = "trace" in (getattr(mac_mod, "KC_MODE", ""), getattr(mac_mod, "KA_MODE", ""))
    beh = getattr(mac_mod, "BEHAVIOR_MODE", "A")
    if (not has_trace) or beh == "B":
        return None, None

    d2 = float(theory_c2.get("D_2", 0.0))
    if d2 <= 1e-12:
        return float("inf"), 0

    max_m2 = float(theory_c2.get("M2_mellin") or 0.0)
    cross_t: Optional[int] = 0 if max_m2 >= 1.0 else None
    for pt in mac_res["curve"]:
        log_m2 = float(pt["tracked_log_m2"])
        if math.isnan(log_m2):
            raise FloatingPointError("Invalid Mellin second moment")
        m2 = math.exp(log_m2) if log_m2 <= math.log(sys.float_info.max) else float("inf")
        max_m2 = max(max_m2, m2)
        if cross_t is None and log_m2 >= 0.0:
            cross_t = int(pt["t"])
    return max_m2, cross_t


def has_finite_window_or_pole(row: Dict[str, Any]) -> bool:
    """Window membership is independent of low-width and stress plot categories."""
    horizon = row["theoretical_T_max"]
    return ((horizon is not None and math.isfinite(horizon))
            or not row["c2_satisfied_at_origin"]
            or row["dynamic_c2_cross_t"] is not None
            or row["macro_pole_cross_t"] is not None)


def classify_regime_category(
    cell: Dict[str, Any],
    theory_c2: Dict[str, Any],
    mac_res: Dict[str, Any],
    mic_res: Dict[str, Any],
    dyn_c2_cross_t: Optional[int] = None,
) -> str:
    if cell["N_dim"] < 2048 or cell["macro_kernel_mode"] == "infinite_width_limit":
        return "LOW_DIM_FINITE_N"
    if bool(theory_c2.get("innate_gauss_pole", False)):
        return "INNATE_NARROW_MU_POLE"
    if not bool(theory_c2.get("c2_satisfied_at_origin", True)):
        return "TRACE_SUPERCRIT_FINITE_TMAX"
    online_kesten_stress = (
        int(cell.get("batch_B", 10)) == 1
        and (float(cell.get("eta_w", 0.0)) / max(1.0 - float(cell.get("gamma", 0.9)), 1e-9)) >= 20.0
    )
    if any(arm.get("numerical_overflow_t") is not None for arm in (mac_res, mic_res)):
        return "NUMERICAL_FAILURE"
    if cell.get("timescale_stress", False) or online_kesten_stress:
        return "STEPSIZE_TIMESCALE_STRESS"
    if dyn_c2_cross_t is not None and dyn_c2_cross_t > 0:
        return "DYNAMIC_C2_CROSSING_SUPERCRIT"
    if mac_res.get("macro_pole_cross_t") is not None:
        return "DYNAMIC_GAUSS_POLE"
    if mic_res.get("empirical_breakdown_t") is not None or mac_res.get("split_unstable_t") is not None:
        return "HALF_SPLIT_INSTABILITY"
    return "HIGH_N_GLOBAL_C2"


def _clean_for_json(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {str(k): _clean_for_json(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_clean_for_json(v) for v in obj]
    if isinstance(obj, float) and not math.isfinite(obj):
        return None
    return obj


def _try_render_plots(
    out_dir: Path,
    config_id: str,
    summary_rows: List[Dict[str, Any]],
    curves_payload: Dict[str, Any],
    contrast_lines_report: List[Dict[str, Any]],
) -> None:
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt

        plt.rcParams.update({
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.labelsize": 9.5,
            "legend.fontsize": 7.5,
            "axes.grid": True,
            "grid.alpha": 0.28,
        })

        fig, axes = plt.subplots(2, 2, figsize=(14.0, 9.2))
        env_rows = [r for r in summary_rows if r["suite_id"] == "S1_EnvFeature_4x4"]
        if env_rows:
            labels = [f"{r['env']}/{r['feature']}" for r in env_rows]
            xs = list(range(len(labels)))
            axes[0, 0].bar([x - 0.18 for x in xs], [r["pre_Tmax_dyn_l2_err_pct"] if r["pre_Tmax_dyn_l2_err_pct"] is not None else math.nan for r in env_rows], width=0.35, label="Dynamics L2 Err (%)", color="#1f77b4")
            axes[0, 0].bar([x + 0.18 for x in xs], [r["pre_Tmax_noise_frob_err_pct"] if r["pre_Tmax_noise_frob_err_pct"] is not None else math.nan for r in env_rows], width=0.35, label="Full Multi-Sector Noise Frob (%)", color="#d62728")
            axes[0, 0].set_xticks(xs)
            axes[0, 0].set_xticklabels(labels, rotation=45, ha="right", fontsize=8)
            axes[0, 0].set_ylabel("Relative Error (%)")
            axes[0, 0].set_title(f"{config_id}: S1 4 Envs x 4 Features Valid-Window Accuracy")
            axes[0, 0].legend()

        rep_candidates = [
            k for k in curves_payload.keys()
            if k in ("S1_EF_E1_G", "S1_EF_E2_G", "S2_ET_A3_E1", "S2_ET_A4_E1", "EF_E1_G", "EF_E2_G")
        ][:4]
        if not rep_candidates:
            rep_candidates = list(curves_payload.keys())[:4]
        colors = ["#1f77b4", "#d62728", "#2ca02c", "#9467bd"]
        for idx, ck in enumerate(rep_candidates):
            cdata = curves_payload[ck]
            mic = cdata["micro_averaged_curve"]
            mac = cdata["macro_dmft_curve"]
            col = colors[idx % len(colors)]
            axes[0, 1].plot([p["t"] for p in mic], [p["w_norm"] for p in mic], color=col, lw=1.9, label=f"{ck} Micro")
            axes[0, 1].plot([p["t"] for p in mac], [p["w_norm"] for p in mac], color=col, lw=1.7, ls="--", label=f"{ck} DMFT")
        axes[0, 1].set_title(f"{config_id}: Critic Norm E[||w_t||_2] Macro DMFT vs 10k-MC")
        axes[0, 1].set_xlabel("Transition Step t")
        axes[0, 1].set_ylabel("E[||w_t||_2]")
        axes[0, 1].legend(fontsize=7, ncol=2)

        reg_order = [
            "HIGH_N_GLOBAL_C2",
            "TRACE_SUPERCRIT_FINITE_TMAX",
            "DYNAMIC_C2_CROSSING_SUPERCRIT",
            "DYNAMIC_GAUSS_POLE",
            "INNATE_NARROW_MU_POLE",
            "HALF_SPLIT_INSTABILITY",
            "NUMERICAL_FAILURE",
            "STEPSIZE_TIMESCALE_STRESS",
            "LOW_DIM_FINITE_N",
        ]
        reg_labels, reg_dyn, reg_noi = [], [], []
        for rg in reg_order:
            sub = [r for r in summary_rows if r["regime_category"] == rg]
            if not sub:
                continue
            d_vals = [r["pre_Tmax_dyn_l2_err_pct"] for r in sub]
            n_vals = [r["pre_Tmax_noise_frob_err_pct"] for r in sub]
            d_clean = [v for v in d_vals if isinstance(v, (int, float)) and math.isfinite(v)]
            n_clean = [v for v in n_vals if isinstance(v, (int, float)) and math.isfinite(v)]
            reg_labels.append(f"{rg.replace('_FINITE_TMAX', '').replace('HIGH_N_', '')}\n"
                              f"dyn {len(d_clean)}/{len(sub)}, noise {len(n_clean)}/{len(sub)}")
            reg_dyn.append(float(statistics.median(d_clean)) if d_clean else math.nan)
            reg_noi.append(float(statistics.median(n_clean)) if n_clean else math.nan)
        xr = list(range(len(reg_labels)))
        axes[1, 0].bar([x - 0.18 for x in xr], reg_dyn, width=0.35, label="Median Valid-Window Dyn Err (%)", color="#2ca02c")
        axes[1, 0].bar([x + 0.18 for x in xr], reg_noi, width=0.35, label="Median Valid-Window Noise Err (%)", color="#ff7f0e")
        axes[1, 0].set_xticks(xr)
        axes[1, 0].set_xticklabels(reg_labels, rotation=22, ha="right", fontsize=7.5)
        axes[1, 0].set_ylabel("Median Relative Error (%)")
        axes[1, 0].set_title(f"{config_id}: Stratified Accuracy Across {len(summary_rows)} Conditions")
        axes[1, 0].legend()

        inf_rows = sorted(
            [r for r in summary_rows if r.get("macro_kernel_mode") == "infinite_width_limit"],
            key=lambda x: x["N_dim"],
        )
        if inf_rows:
            ns = [r["N_dim"] for r in inf_rows]
            def errors(key):
                return [r[key] if r[key] is not None else math.nan for r in inf_rows]

            f_dyn = errors("full_T1000_field_dyn_l2_err_pct")
            f_noi = errors("full_T1000_field_noise_frob_err_pct")
            observed = [v for v in f_dyn + f_noi if math.isfinite(v)]
            ax = axes[1, 1]
            ax.set_xscale("log")
            if observed and min(observed) > 0.0:
                ax.set_yscale("log")
            if not observed:
                ax.text(0.5, 0.5, "No paired full-horizon field errors", transform=ax.transAxes, ha="center")
                ax.set_xlim(min(ns) / 1.1, max(ns) * 1.1)
            ax.plot(ns, f_dyn, "o-", lw=2.0, color="#1f77b4", label="Field mean L2")
            ax.plot(ns, f_noi, "s--", lw=1.8, color="#d62728", label="Field covariance Frobenius")
            if math.isfinite(f_dyn[0]) and f_dyn[0] > 0.0:
                ref_scale = f_dyn[0] * math.sqrt(float(ns[0]))
                ax.plot(ns, [ref_scale / math.sqrt(float(n_v)) for n_v in ns], ":", lw=1.5,
                        color="#555555", label="1/sqrt(N) reference")
            axes[1, 1].set_xlabel("Feature Dimension N (Log Scale)")
            axes[1, 1].set_ylabel("Error vs Infinite-Width Limit (%)")
            axes[1, 1].set_title(f"{config_id}: S7a Field Errors by Feature Dimension")
            axes[1, 1].legend()
        else:
            axes[1, 1].plot([0, 1], [0, 1], alpha=0.0)
            axes[1, 1].set_title(f"{config_id}: All Suites Completed")

        fig.tight_layout()
        fig.savefig(out_dir / f"{config_id}_macro_vs_micro_verification.png", dpi=200)
        plt.close(fig)

        if contrast_lines_report:
            n_cl = len(contrast_lines_report)
            ncols = 4
            nrows = max(1, (n_cl + ncols - 1) // ncols)
            fig2, axes2 = plt.subplots(nrows, ncols, figsize=(18.5, 3.8 * nrows))
            flat_axes = list(axes2.flatten()) if hasattr(axes2, "flatten") else [axes2]
            palette = ["#1f77b4", "#d62728", "#2ca02c", "#9467bd", "#ff7f0e", "#17becf", "#8c564b", "#e377c2", "#7f7f7f"]

            for idx_cl, cl_item in enumerate(contrast_lines_report):
                ax = flat_axes[idx_cl]
                obs_key = cl_item.get("primary_observable", "w_norm")
                point_by_id = {p["cell_id"]: p for p in cl_item.get("points", [])}
                for c_i, cid in enumerate(cl_item.get("matched_cell_ids", [])):
                    if cid not in curves_payload:
                        continue
                    cd = curves_payload[cid]
                    mic_c = cd["micro_averaged_curve"]
                    mac_c = cd["macro_dmft_curve"]
                    col = palette[c_i % len(palette)]
                    short_tag = cid.split("_", 2)[-1]
                    point = point_by_id.get(cid, {})
                    axis = cl_item["varying_axis"]
                    field = {"feature_dim_N": "N_dim", "eta_pi_over_eta_w": "eta_ratio_pi_over_w"}.get(axis, axis)
                    if field in point:
                        short_tag = str(point[field])
                    sparse = obs_key.startswith("return_")
                    pairs = [(m, a) for m, a in zip(mic_c, mac_c) if m["t"] == a["t"]
                             and all(p.get(obs_key) is not None and (not sparse or p.get("return_evaluated", True))
                                     for p in (m, a))]
                    ts = [m["t"] for m, _ in pairs]
                    mark = sparse or len(ts) < 2
                    ax.plot(ts, [m[obs_key] for m, _ in pairs], color=col, lw=1.6, label=short_tag,
                            marker="." if mark else None, ms=3)
                    ax.plot(ts, [a[obs_key] for _, a in pairs], color=col, lw=1.4, ls="--", alpha=0.88,
                            marker="x" if mark else None, ms=3)
                lid_short = cl_item["line_id"].split("_")[0]
                observable = {
                    "max_vs": r"Actor only: $\max_s\,\mathrm{Var}(m_\pi)$",
                    "max_gap_var": r"$\max_s\,\mathrm{Var}(m_\pi-m_\mu)$",
                    "w_norm": r"$\mathrm{E}\Vert w\Vert_2$",
                    "return_pi": r"$\mathrm{E}\,J_{1000}(\pi)$",
                }.get(obs_key, obs_key)
                title = f"{lid_short} ({cl_item['varying_axis']})"
                if lid_short in ("CL06", "CL15"):
                    title += r" · trace reference $\gamma\approx0.9345$"
                ax.set_title(title, fontsize=9.5)
                ax.set_xlabel("Transitions t", fontsize=8)
                ax.set_ylabel(observable, fontsize=8)
                ax.legend(fontsize=6.2, ncol=2)

            for extra_ax in flat_axes[len(contrast_lines_report):]:
                extra_ax.axis("off")

            fig2.suptitle(
                f"{config_id} | {n_cl} contrasts over all common times (solid = 10k-trajectory micro, dashed = macro)",
                fontsize=12.5,
                y=1.01,
            )
            fig2.tight_layout()
            fig2.savefig(out_dir / f"{config_id}_contrast_lines_panels.png", dpi=190, bbox_inches="tight")
            plt.close(fig2)
    except Exception as exc:
        raise RuntimeError(f"Cannot render figures for {config_id}") from exc


def _evaluate_cell_pair(
    cell: Dict[str, Any],
    mic_res: Dict[str, Any],
    mac_res: Dict[str, Any],
    wall_sec: float,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    N_cell = int(cell["N_dim"])
    T_cell = int(cell["T_horizon"])
    k_mode = str(cell["macro_kernel_mode"])

    K_phi_mic = mic_res["K_phi"]
    K_psi_mic = mic_res["K_psi"]
    K_phi_mac = mac_res["K_phi"]
    K_psi_mac = mac_res["K_psi"]
    matched_basis = (k_mode == "matched_gram") and (cell["micro_table_seed"] == cell["macro_table_seed"])
    if matched_basis:
        torch.testing.assert_close(K_phi_mic, K_phi_mac, rtol=1e-11, atol=1e-12)
        torch.testing.assert_close(K_psi_mic, K_psi_mac, rtol=1e-11, atol=1e-12)
    for arm in (mic_res, mac_res):
        if arm.get("return_protocol") != "J1000_uniform_gamma_0.995":
            raise ValueError("Incompatible frozen-policy return protocol")
        for key in ("T_horizon", "N_dim", "R_traj", "batch_B", "env", "feature"):
            if arm[key] != cell[key]:
                raise ValueError(f"Cell/arm disagreement: {key}")
    if mic_res["config_id"] != mac_res["config_id"]:
        raise ValueError("Different configurations in comparison")

    theory_c2 = mac_res["theory_c2"]
    innate_pole = bool(theory_c2.get("innate_gauss_pole", False))
    t_max_theory = mac_res["theoretical_T_max"]
    max_dyn_m2, dyn_c2_cross_t = _compute_dynamic_m2_crossing(theory_c2, mac_res)
    regime_cat = classify_regime_category(cell, theory_c2, mac_res, mic_res, dyn_c2_cross_t=dyn_c2_cross_t)
    last_common_t, curve_cap_t, cap_reason = _comparison_window(cell, mic_res, mac_res)
    shared_cks = sorted((set(mic_res["checkpoints"]) & set(mac_res["checkpoints"])) - {0})
    for arm in (mic_res, mac_res):
        if any(n not in shared_cks and 0 < n * cell["batch_B"] <= last_common_t for n in arm["checkpoints"]):
            raise ValueError("One-sided checkpoint in the comparison interval")
    diagnostic = []
    for n in shared_cks:
        t = n * cell["batch_B"]
        info = _checkpoint_metrics(mic_res["checkpoints"][n], mac_res["checkpoints"][n],
                                   cell["delta_m"], matched_basis, K_phi_mic, K_psi_mic)
        diagnostic.append({"n": n, "t": t, "in_window": t <= curve_cap_t, **info})

    valid = [ck for ck in diagnostic if ck["in_window"]]
    full = diagnostic if shared_cks and shared_cks[-1] * cell["batch_B"] == T_cell else []

    def average(records: List[Dict[str, Any]], key: str) -> Optional[float]:
        vals = [ck[key] for ck in records if ck[key] is not None]
        return round(statistics.mean(vals), 4) if vals else None

    curve_metrics = {}
    for key in ("w_norm", "w_rms", "theta_norm", "theta_rms", "mu_norm", "return_pi",
                "return_mu", "y_norm", "eta_norm", "exact_norm", "trace_norm"):
        value = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], key, max_t=curve_cap_t)
        curve_metrics[f"{key}_curve_l2_err_pct"] = round(value, 4) if value is not None else None

    mac_by_n = {pt["n"]: pt for pt in mac_res["curve"]}
    norm_order_ratio = 1.0
    for nkey in ("w_norm", "theta_norm"):
        valid_pairs: List[Tuple[float, float]] = []
        for mpt in mic_res["curve"]:
            n_step = mpt["n"]
            if n_step == 0 or n_step not in mac_by_n:
                continue
            if mpt["t"] > curve_cap_t:
                continue
            vm = mpt.get(nkey)
            vd = mac_by_n[n_step].get(nkey)
            if isinstance(vm, (int, float)) and isinstance(vd, (int, float)):
                if not math.isfinite(vd) or not math.isfinite(vm):
                    raise FloatingPointError(f"Nonfinite {nkey} at n={n_step}")
                else:
                    valid_pairs.append((float(vm), float(vd)))
        if valid_pairs:
            peak_ref = max((min(a, b) for a, b in valid_pairs), default=0.0)
            eps_scale = max(0.1, 0.05 * max(peak_ref, 0.0))
            for vm_f, vd_f in valid_pairs:
                lo_n = max(min(vm_f, vd_f), 0.0)
                hi_n = max(max(vm_f, vd_f), 0.0)
                norm_order_ratio = max(norm_order_ratio, _norm_ratio(hi_n, lo_n, eps_scale))

    max_split_pct = max((pt["half_split_cov_discrepancy_pct"] for pt in mic_res["curve"]
                         if pt.get("half_split_cov_discrepancy_pct") is not None), default=None)
    returns = ("return_pi", "return_mu")
    paired_returns = [
        (m, mac_by_n[m["n"]]) for m in mic_res["curve"]
        if m["n"] > 0 and m["t"] <= curve_cap_t and m["n"] in mac_by_n
        and all(row.get("return_evaluated", False)
                and all(isinstance(row.get(k), (float, int)) and math.isfinite(row[k])
                        for k in returns) for row in (m, mac_by_n[m["n"]]))
    ]
    common = paired_returns[-1] if paired_returns else None
    failure = mic_res.get("failure") or {}
    final_returns = {
        f"final_{key}_{arm}": round(common[idx][key], 5) if common else None
        for idx, arm in enumerate(("micro", "macro")) for key in returns
    }
    active_mov = mic_res.get("active_movable_sectors", ["w", "theta_pi"])

    row: Dict[str, Any] = {
        "cell_id": cell["cell_id"],
        "suite_id": cell["suite_id"],
        "grid_section": cell["grid_section"],
        "contrast_lines": ";".join(cell["contrast_lines"]),
        "regime_category": regime_cat,
        "solver_backend": mac_res.get("solver_backend", ""),
        "active_movable_sectors": "+".join(active_mov),
        "macro_kernel_mode": k_mode,
        "env": cell["env"],
        "feature": cell["feature"],
        "N_dim": N_cell,
        "R_traj": mic_res["R_traj"],
        "Q_particles": mac_res.get("Q_particles"),
        "Q_particles_requested": mac_res.get("Q_particles_requested"),
        "gaussian_state_nodes": mac_res.get("gaussian_state_nodes"),
        "gaussian_return_nodes": mac_res.get("gaussian_return_nodes"),
        "gaussian_norm_nodes": mac_res.get("gaussian_norm_nodes"),
        "metric_space": "parameter" if matched_basis else "field",
        "return_protocol": mic_res["return_protocol"],
        "comparison_protocol": "full_state_same_outer_step_v2",
        "effective_gram_rank": mic_res.get("effective_gram_rank_phi", min(S, N_cell)),
        "gamma": cell["gamma"],
        "delta_m": cell["delta_m"],
        "sigma_pi": cell["sigma_pi"],
        "sigma_mu": cell["sigma_mu"],
        "batch_B": cell["batch_B"],
        "eta_w": cell["eta_w"],
        "eta_pi": cell["eta_pi"],
        "eta_y": cell["eta_y"],
        "eta_f": cell["eta_f"],
        "eta_mu_track": cell["eta_mu_track"],
        "micro_table_seed": cell["micro_table_seed"],
        "macro_table_seed": cell["macro_table_seed"],
        "eta_ratio_pi_over_w": cell["eta_ratio_pi_over_w"],
        "T_horizon": T_cell,
        "D_2": round(theory_c2["D_2"], 6),
        "v_crit": round(theory_c2["v_crit"], 6) if math.isfinite(theory_c2["v_crit"]) else None,
        "pareto_p_pole": round(theory_c2["pareto_p_pole"], 5) if theory_c2.get("pareto_p_pole") is not None else None,
        "innate_gauss_pole": innate_pole,
        "M2_mellin": round(theory_c2["M2_mellin"], 6) if math.isfinite(theory_c2["M2_mellin"]) else None,
        "max_dynamic_M2": round(max_dyn_m2, 6) if (max_dyn_m2 is not None and math.isfinite(max_dyn_m2)) else None,
        "dynamic_c2_cross_t": dyn_c2_cross_t,
        "dynamic_m2_protocol": (
            {"M": "next_action_carried_state", "T": "next_action_uniform_reset"}.get(
                _get_macro_mod().SAMPLING_MODE) if max_dyn_m2 is not None else None
        ),
        "kesten_kappa": round(theory_c2["kesten_kappa"], 5) if theory_c2.get("kesten_kappa") is not None else None,
        "c2_satisfied_at_origin": bool(theory_c2["c2_satisfied_at_origin"]),
        "theoretical_T_max": t_max_theory,
        "macro_pole_cross_t": mac_res["macro_pole_cross_t"],
        "gaussian_reference_pole_t": mac_res.get("gaussian_reference_pole_t"),
        "empirical_mc_breakdown_t": mic_res["empirical_breakdown_t"],
        "macro_split_unstable_t": mac_res.get("split_unstable_t"),
        "numerical_overflow_t": mic_res.get("numerical_overflow_t"),
        "macro_numerical_overflow_t": mac_res.get("numerical_overflow_t"),
        "micro_failure_block": failure.get("block"),
        "micro_failure_reason": failure.get("reason"),
        "micro_failure_count": failure.get("count"),
        "micro_failure_first_trajectory": failure.get("first_trajectory"),
        "explicit_10k_span_residual": mic_res.get("explicit_10k_span_residual"),
        "sampled_target_return_n": (mic_res.get("sampled_target_return") or {}).get("n"),
        "sampled_target_return_residual": (mic_res.get("sampled_target_return") or {}).get("mean_residual"),
        "sampled_target_return_se": (mic_res.get("sampled_target_return") or {}).get("residual_standard_error"),
        "last_common_t": last_common_t,
        "valid_window_end_t": curve_cap_t,
        "valid_window_reason": cap_reason,
        "valid_checkpoint_count": len(valid),
        "valid_return_count": len(paired_returns),
        "max_mc_half_split_cov_pct": round(max_split_pct, 3) if max_split_pct is not None else None,
        "valid_window_norm_order_ratio": round(norm_order_ratio, 4) if curve_cap_t > 0 else None,
        "max_valid_micro_spread_pct": max((pt["micro_spread_pct"] for pt in valid
                                           if pt["micro_spread_pct"] is not None), default=None),
        "pre_Tmax_dyn_l2_err_pct": average(valid, "dyn_l2_err_pct"),
        "pre_Tmax_charge_dyn_l2_err_pct": average(valid, "charge_dyn_l2_err_pct"),
        "pre_Tmax_noise_frob_err_pct": average(valid, "noise_frob_err_pct"),
        "full_T1000_dyn_l2_err_pct": average(full, "dyn_l2_err_pct"),
        "full_T1000_noise_frob_err_pct": average(full, "noise_frob_err_pct"),
        "full_T1000_noise_excess_over_mc_pct": None,  # deprecated empirical subtraction
        "full_T1000_field_dyn_l2_err_pct": average(full, "field_dyn_l2_err_pct"),
        "full_T1000_field_noise_frob_err_pct": average(full, "field_noise_frob_err_pct"),
        **curve_metrics,
        "final_return_n": common[0]["n"] if common else None,
        **final_returns,
        "cell_wall_sec": round(wall_sec, 3),
    }
    curve_entry = {
        "meta": row,
        "checkpoint_diagnostics": diagnostic,
        "sampled_target_return": mic_res.get("sampled_target_return"),
        "first_split_dominance": mic_res.get("first_split_dominance"),
        "micro_averaged_curve": mic_res["curve"],
        "macro_dmft_curve": mac_res["curve"],
    }
    if mac_res.get("markov_psd_audit") is not None:
        curve_entry["markov_psd_audit"] = mac_res["markov_psd_audit"]
    return row, curve_entry


def _terminate_shard_procs(procs: List[subprocess.Popen[str]]) -> None:
    for p in list(procs):
        try:
            if p.poll() is None:
                p.terminate()
        except Exception:
            pass
    for p in list(procs):
        try:
            if p.poll() is None:
                p.wait(timeout=1.5)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass


def _iter_sharded_cell_results(
    *,
    task: str,
    grid_json_path: Path,
    config_id: str,
    cells: List[Dict[str, Any]],
    eff_workers: int,
    script_dir: Path,
    active_procs: List[subprocess.Popen[str]],
    macro_cache_dir: Optional[Path] = None,
) -> Iterator[Tuple[int, Dict[str, Any], Any]]:
    """
    Spawns `eff_workers` independent OS Python processes (each owning an isolated CUDA context
    on GPU with bounded CPU threads, and zero POSIX SemLock / `/dev/shm` semaphore dependency),
    round-robin sharded (`c_idx % eff_workers == w`), and yields `(c_idx, cell, result)` in
    strict sequential order `0 .. len(cells) - 1`.
    """
    tmp_shard_dir = Path(tempfile.mkdtemp(prefix=f"dmft_shards_{config_id}_{task}_"))
    runner_self = str((script_dir / "remote_grid_runner.py").resolve())
    grid_abs = str(grid_json_path.resolve())
    procs: List[subprocess.Popen[str]] = []
    try:
        for w_idx in range(eff_workers):
            shard_cmd = [
                sys.executable,
                "-u",
                runner_self,
                "--grid-json", grid_abs,
                "--config-id", config_id,
                "--_shard-task", task,
                "--_shard-idx", str(w_idx),
                "--_shard-count", str(eff_workers),
                "--_shard-dir", str(tmp_shard_dir),
            ]
            if macro_cache_dir is not None:
                shard_cmd.extend(["--macro-cache-dir", str(macro_cache_dir.resolve())])
            p = subprocess.Popen(
                shard_cmd,
                cwd=str(script_dir),
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            procs.append(p)
            active_procs.append(p)

        for c_idx, cell in enumerate(cells):
            cell_pt = tmp_shard_dir / f"cell_{c_idx:04d}.pt"
            owner_w = c_idx % eff_workers
            while not cell_pt.exists():
                rc = procs[owner_w].poll()
                if rc is not None and not cell_pt.exists():
                    out_err = ""
                    try:
                        if procs[owner_w].stdout is not None:
                            out_err = procs[owner_w].stdout.read()
                    except Exception:
                        pass
                    raise RuntimeError(
                        f"Shard worker {owner_w}/{eff_workers} (task={task}, cell={cell['cell_id']}) "
                        f"exited unexpectedly with code {rc}:\n{out_err[-2500:]}"
                    )
                time.sleep(0.025)
            obj = torch.load(cell_pt, map_location="cpu", **_LOAD_OPTIONS)
            try:
                cell_pt.unlink()
            except OSError:
                pass
            yield c_idx, cell, obj

        for w_idx, p in enumerate(procs):
            rc = p.wait(timeout=30.0)
            if rc != 0:
                out_err = p.stdout.read() if p.stdout is not None else ""
                raise RuntimeError(f"Shard worker {w_idx} exited with code {rc}:\n{out_err[-2000:]}")
    finally:
        _terminate_shard_procs(procs)
        active_procs.clear()
        shutil.rmtree(tmp_shard_dir, ignore_errors=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--grid-json", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, default=None)
    ap.add_argument("--defer-plots", action="store_true", help="Render validated results on the collecting host")
    ap.add_argument("--config-id", type=str, required=True)
    ap.add_argument(
        "--mode",
        type=str,
        default="full",
        choices=["full", "micro-only", "macro-and-merge"],
    )
    ap.add_argument("--micro-cache", type=Path, default=None)
    ap.add_argument("--require-micro-cache", action="store_true",
                    help="Refresh only the macro results. Stop if a cached MC cell cannot be reused.")
    ap.add_argument("--micro-code-sha256", type=str, default=None)
    ap.add_argument("--macro-cache-dir", type=Path, default=None)
    ap.add_argument("--cell-workers", type=int, default=1)
    ap.add_argument("--cuda-memory-fraction", type=float, default=os.getenv("DMFT_CUDA_MEMORY_FRACTION", "0.82"),
                    help="Total fraction of CUDA memory shared by the cell workers")
    ap.add_argument("--_shard-task", dest="shard_task", type=str, default=None, choices=["micro", "macro", "full"])
    ap.add_argument("--_shard-idx", dest="shard_idx", type=int, default=0)
    ap.add_argument("--_shard-count", dest="shard_count", type=int, default=1)
    ap.add_argument("--_shard-dir", dest="shard_dir", type=Path, default=None)
    args = ap.parse_args()

    script_dir = Path(__file__).resolve().parent
    if str(script_dir) not in sys.path:
        sys.path.insert(0, str(script_dir))

    grid_bytes = args.grid_json.read_bytes()
    grid_sha256 = hashlib.sha256(grid_bytes).hexdigest()
    grid_cfg = json.loads(grid_bytes.decode("utf-8"))
    defaults = grid_cfg.get("global_defaults", {})
    master_seed = int(defaults.get("master_seed", 20261208))

    cells, suite_manifests, contrast_lines = expand_grid_cells(grid_cfg)
    device_str = "cuda" if torch.cuda.is_available() else "cpu"
    workers = args.shard_count if args.shard_task else max(1, min(int(args.cell_workers), len(cells), 8))
    memory_limit = _configure_cuda_allocator(args.cuda_memory_fraction, workers)
    if args.shard_task is None and workers > 1:
        os.environ["DMFT_CUDA_MEMORY_FRACTION"] = str(args.cuda_memory_fraction)

    macro_py_path = script_dir / "macro_dmft_impl.py"
    disk_macro_sha = _sha256_file(macro_py_path) if macro_py_path.exists() else ""
    macro_ckpt_dir: Optional[Path] = None
    if args.macro_cache_dir is not None and disk_macro_sha:
        base_mc_dir = args.macro_cache_dir.resolve()
        base_mc_dir.mkdir(parents=True, exist_ok=True)
        ckpt_key = f"{args.config_id}_g{grid_sha256[:12]}_m{disk_macro_sha[:16]}_s{master_seed}"
        macro_ckpt_dir = base_mc_dir / ckpt_key
        macro_ckpt_dir.mkdir(parents=True, exist_ok=True)
        if args.shard_task is None:
            for old_sub in base_mc_dir.glob(f"{args.config_id}_g*"):
                if old_sub.is_dir() and old_sub.name != ckpt_key:
                    shutil.rmtree(old_sub, ignore_errors=True)

    # =========================================================================
    # INTERNAL SHARD WORKER ENTRYPOINT (`--_shard-task {micro,macro,full}`)
    # =========================================================================
    if args.shard_task is not None:
        assert args.shard_dir is not None
        args.shard_dir.mkdir(parents=True, exist_ok=True)
        for c_idx, cell in enumerate(cells):
            if c_idx % args.shard_count != args.shard_idx:
                continue
            if args.shard_task == "micro":
                res_obj: Any = _exec_micro_cell(c_idx, cell, master_seed, device_str)
            elif args.shard_task == "macro":
                mac_cached = _load_macro_cell_ckpt(macro_ckpt_dir, c_idx, cell["cell_id"])
                if mac_cached is not None:
                    res_obj = mac_cached
                else:
                    res_obj = _exec_macro_cell(c_idx, cell, master_seed, device_str)
                    _save_macro_cell_ckpt(macro_ckpt_dir, c_idx, cell["cell_id"], res_obj)
            else:
                res_obj = _exec_full_cell(c_idx, cell, master_seed, device_str, macro_ckpt_dir=macro_ckpt_dir)
            tmp_f = args.shard_dir / f".cell_{c_idx:04d}.pt.tmp.{os.getpid()}"
            fin_f = args.shard_dir / f"cell_{c_idx:04d}.pt"
            torch.save(res_obj, tmp_f)
            os.replace(tmp_f, fin_f)
        return

    eff_workers = workers
    gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU"

    micro_py_path = script_dir / "micro_mc_impl.py"
    disk_micro_sha = _sha256_file(micro_py_path) if micro_py_path.exists() else ""
    expected_micro_sha = args.micro_code_sha256 or disk_micro_sha
    if args.micro_code_sha256 and disk_micro_sha and args.micro_code_sha256 != disk_micro_sha:
        raise ValueError("Stored microscopic code does not match the reviewed version")

    active_procs: List[subprocess.Popen[str]] = []

    def _sig_handler(signum: int, _frame: Any) -> None:
        _terminate_shard_procs(active_procs)
        sys.exit(128 + signum)

    signal.signal(signal.SIGTERM, _sig_handler)
    signal.signal(signal.SIGHUP, _sig_handler)

    # =========================================================================
    # Optional micro cache for an approved run
    # =========================================================================
    if args.mode == "micro-only":
        if args.micro_cache is None:
            raise ValueError("--micro-cache is required when --mode micro-only")
        cache_path = args.micro_cache.resolve()
        cache_path.parent.mkdir(parents=True, exist_ok=True)

        print(f"=== [{args.config_id}] ASYNC MICRO-ONLY 10k-TRAJECTORY GPU PRECOMPUTE ===", flush=True)
        print(
            f"Device: {gpu_name} | PyTorch {torch.__version__} | Total Conditions={len(cells)} | "
            f"Suites={len(suite_manifests)} | CellWorkers={eff_workers} | TorchThreads={_TORCH_THREADS}",
            flush=True,
        )

        if cache_path.exists():
            try:
                old_cache = torch.load(cache_path, map_location="cpu", **_LOAD_OPTIONS)
                if (
                    isinstance(old_cache, dict)
                    and old_cache.get("config_id") == args.config_id
                    and old_cache.get("grid_sha256") == grid_sha256
                    and old_cache.get("micro_code_sha256") == expected_micro_sha
                    and old_cache.get("master_seed") == master_seed
                    and isinstance(old_cache.get("cells"), dict)
                    and all(c["cell_id"] in old_cache["cells"] for c in cells)
                ):
                    w_old = float(old_cache.get("micro_wall_seconds", 0.0))
                    print(
                        f"=== [{args.config_id}] MICRO-ONLY CACHE REUSED: {len(cells)}/{len(cells)} CONDITIONS VERIFIED AT {cache_path} (orig={w_old}s) ===",
                        flush=True,
                    )
                    return
            except Exception:
                pass

        t_mc0 = time.monotonic()
        cached_cells: Dict[str, Dict[str, Any]] = {}
        current_suite_banner: Optional[str] = None

        if eff_workers > 1:
            stream_it = _iter_sharded_cell_results(
                task="micro",
                grid_json_path=args.grid_json,
                config_id=args.config_id,
                cells=cells,
                eff_workers=eff_workers,
                script_dir=script_dir,
                active_procs=active_procs,
            )
            for c_idx, cell, mic_res in stream_it:
                if cell["suite_id"] != current_suite_banner:
                    current_suite_banner = cell["suite_id"]
                    print(f"--- [Suite {current_suite_banner}: {cell['suite_title']}] ---", flush=True)
                cached_cells[cell["cell_id"]] = {
                    "c_idx": c_idx,
                    "seed": master_seed + c_idx * 131,
                    "mic_res": mic_res,
                }
                el = float(mic_res.get("elapsed_sec", 0.0))
                print(
                    f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | MICRO-MC CACHED | "
                    f"N={int(cell['N_dim']):<5d} | R={int(cell['R_traj']):<5d} | "
                    f"cbar_norm={mic_res.get('final_cbar_norm', 0.0):.5f} ({el:.2f}s)",
                    flush=True,
                )
        else:
            _get_micro_mod()
            for c_idx, cell in enumerate(cells):
                if cell["suite_id"] != current_suite_banner:
                    current_suite_banner = cell["suite_id"]
                    print(f"--- [Suite {current_suite_banner}: {cell['suite_title']}] ---", flush=True)
                mic_res = _exec_micro_cell(c_idx, cell, master_seed, device_str)
                cached_cells[cell["cell_id"]] = {
                    "c_idx": c_idx,
                    "seed": master_seed + c_idx * 131,
                    "mic_res": mic_res,
                }
                el = float(mic_res.get("elapsed_sec", 0.0))
                print(
                    f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | MICRO-MC CACHED | "
                    f"N={int(cell['N_dim']):<5d} | R={int(cell['R_traj']):<5d} | "
                    f"cbar_norm={mic_res.get('final_cbar_norm', 0.0):.5f} ({el:.2f}s)",
                    flush=True,
                )

        mc_wall = round(time.monotonic() - t_mc0, 3)
        payload = {
            "cache_format_version": "3.2",
            "config_id": args.config_id,
            "micro_code_sha256": expected_micro_sha,
            "grid_sha256": grid_sha256,
            "master_seed": master_seed,
            "total_cells": len(cells),
            "micro_wall_seconds": mc_wall,
            "gpu_device": gpu_name,
            "cuda_memory_fraction_per_worker": memory_limit,
            "cuda_peak_allocated_bytes": int(torch.cuda.max_memory_allocated(0)) if device_str == "cuda" and eff_workers == 1 else None,
            "cells": cached_cells,
        }
        tmp_cache = cache_path.parent / f".{cache_path.name}.tmp.{os.getpid()}"
        torch.save(payload, tmp_cache)
        os.replace(tmp_cache, cache_path)
        print(
            f"=== [{args.config_id}] MICRO-ONLY CACHE READY: {len(cells)}/{len(cells)} CONDITIONS SAVED TO {cache_path} IN {mc_wall}s ===",
            flush=True,
        )
        return

    # =========================================================================
    # MODE 2 & 3: `--mode macro-and-merge` or `--mode full`
    # =========================================================================
    if args.out_dir is None:
        raise ValueError("--out-dir is required for --mode full and --mode macro-and-merge")
    out_dir = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    mode_banner = (
        "GPU MACRO-DMFT + CACHED 10k-MC MERGE VERIFICATION"
        if args.mode == "macro-and-merge"
        else "GPU DMFT vs 10k-MC Expanded Matrix-Grid Verification"
    )
    print(f"=== [{args.config_id}] {mode_banner} ===", flush=True)
    print(
        f"Device: {gpu_name} | PyTorch {torch.__version__} | Total Conditions={len(cells)} | "
        f"Suites={len(suite_manifests)} | Contrast Lines={len(contrast_lines)} | "
        f"Mode={args.mode} | CellWorkers={eff_workers} | TorchThreads={_TORCH_THREADS}",
        flush=True,
    )

    precomputed_cells: Dict[str, Dict[str, Any]] = {}
    precomputed_micro_wall: Optional[float] = None
    if args.mode == "macro-and-merge" and args.micro_cache is not None and args.micro_cache.exists():
        try:
            loaded = torch.load(args.micro_cache, map_location="cpu", **_LOAD_OPTIONS)
            sha_ok = (not expected_micro_sha) or (loaded.get("micro_code_sha256") == expected_micro_sha)
            if (
                isinstance(loaded, dict)
                and loaded.get("config_id") == args.config_id
                and loaded.get("grid_sha256") == grid_sha256
                and loaded.get("master_seed") == master_seed
                and sha_ok
                and isinstance(loaded.get("cells"), dict)
            ):
                precomputed_cells = loaded["cells"]
                precomputed_micro_wall = float(loaded.get("micro_wall_seconds", 0.0))
                print(
                    f"Micro-MC Cache: VERIFIED ({len(precomputed_cells)}/{len(cells)} cells, "
                    f"sha256={str(loaded.get('micro_code_sha256', ''))[:12]}, precompute_wall={precomputed_micro_wall}s)",
                    flush=True,
                )
            else:
                print(
                    f"[WARN] Micro-MC cache metadata mismatch (sha_ok={sha_ok}); falling back to inline Micro+Macro computation.",
                    flush=True,
                )
        except Exception as exc:
            print(f"[WARN] Failed to load Micro-MC cache `{args.micro_cache}` ({exc}); falling back to inline computation.", flush=True)
    elif args.mode == "macro-and-merge":
        print("[WARN] Micro-MC cache file not found; falling back to inline Micro+Macro computation.", flush=True)

    t_wall0 = time.monotonic()
    summary_rows: List[Dict[str, Any]] = []
    curves_payload: Dict[str, Any] = {}
    current_suite_banner = None

    use_full_cache = (args.mode == "macro-and-merge") and all(
        (c["cell_id"] in precomputed_cells and precomputed_cells[c["cell_id"]].get("seed") == master_seed + idx * 131)
        for idx, c in enumerate(cells)
    )
    if args.require_micro_cache and not use_full_cache:
        raise RuntimeError("Macro refresh requires a matching MC cache for every grid condition.")

    if eff_workers > 1:
        if use_full_cache:
            stream_mac = _iter_sharded_cell_results(
                task="macro",
                grid_json_path=args.grid_json,
                config_id=args.config_id,
                cells=cells,
                eff_workers=eff_workers,
                script_dir=script_dir,
                active_procs=active_procs,
                macro_cache_dir=args.macro_cache_dir,
            )
            for c_idx, cell, mac_res in stream_mac:
                if cell["suite_id"] != current_suite_banner:
                    current_suite_banner = cell["suite_id"]
                    print(f"--- [Suite {current_suite_banner}: {cell['suite_title']}] ---", flush=True)
                mic_res = precomputed_cells[cell["cell_id"]]["mic_res"]
                c_wall = float(mac_res.get("elapsed_sec", 0.0))
                row, curve_entry = _evaluate_cell_pair(cell, mic_res, mac_res, c_wall)
                summary_rows.append(row)
                curves_payload[cell["cell_id"]] = curve_entry
                disp_dyn = row["pre_Tmax_dyn_l2_err_pct"]
                disp_noi = row["pre_Tmax_noise_frob_err_pct"]
                print(
                    f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | REGIME={row['regime_category']:<27} | "
                    f"N={int(cell['N_dim']):<5d} | T_max={str(row['theoretical_T_max']):<6} | "
                    f"DynErr={_fmt_pct(disp_dyn)} | NoiseErr={_fmt_pct(disp_noi)} | RetErr={_fmt_pct(row['return_pi_curve_l2_err_pct'])} "
                    f"(macro={row['cell_wall_sec']:.2f}s+cache)",
                    flush=True,
                )
        else:
            stream_full = _iter_sharded_cell_results(
                task="full",
                grid_json_path=args.grid_json,
                config_id=args.config_id,
                cells=cells,
                eff_workers=eff_workers,
                script_dir=script_dir,
                active_procs=active_procs,
                macro_cache_dir=args.macro_cache_dir,
            )
            for c_idx, cell, pair_obj in stream_full:
                if cell["suite_id"] != current_suite_banner:
                    current_suite_banner = cell["suite_id"]
                    print(f"--- [Suite {current_suite_banner}: {cell['suite_title']}] ---", flush=True)
                mic_res, mac_res, c_wall = pair_obj
                row, curve_entry = _evaluate_cell_pair(cell, mic_res, mac_res, c_wall)
                summary_rows.append(row)
                curves_payload[cell["cell_id"]] = curve_entry
                disp_dyn = row["pre_Tmax_dyn_l2_err_pct"]
                disp_noi = row["pre_Tmax_noise_frob_err_pct"]
                print(
                    f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | REGIME={row['regime_category']:<27} | "
                    f"N={int(cell['N_dim']):<5d} | T_max={str(row['theoretical_T_max']):<6} | "
                    f"DynErr={_fmt_pct(disp_dyn)} | NoiseErr={_fmt_pct(disp_noi)} | RetErr={_fmt_pct(row['return_pi_curve_l2_err_pct'])} "
                    f"({row['cell_wall_sec']:.2f}s)",
                    flush=True,
                )
    else:
        for c_idx, cell in enumerate(cells):
            if cell["suite_id"] != current_suite_banner:
                current_suite_banner = cell["suite_id"]
                print(f"--- [Suite {current_suite_banner}: {cell['suite_title']}] ---", flush=True)
            t_c0 = time.monotonic()
            cached_hit = (
                cell["cell_id"] in precomputed_cells
                and precomputed_cells[cell["cell_id"]].get("seed") == master_seed + c_idx * 131
            )
            if cached_hit:
                mic_res = precomputed_cells[cell["cell_id"]]["mic_res"]
            else:
                mic_res = _exec_micro_cell(c_idx, cell, master_seed, device_str)
            mac_ckpt_hit = False
            mac_cached_opt = _load_macro_cell_ckpt(macro_ckpt_dir, c_idx, cell["cell_id"])
            if mac_cached_opt is not None:
                mac_res = mac_cached_opt
                mac_ckpt_hit = True
            else:
                mac_res = _exec_macro_cell(c_idx, cell, master_seed, device_str)
                _save_macro_cell_ckpt(macro_ckpt_dir, c_idx, cell["cell_id"], mac_res)
            c_wall = time.monotonic() - t_c0
            row, curve_entry = _evaluate_cell_pair(cell, mic_res, mac_res, c_wall)
            summary_rows.append(row)
            curves_payload[cell["cell_id"]] = curve_entry

            disp_dyn = row["pre_Tmax_dyn_l2_err_pct"]
            disp_noi = row["pre_Tmax_noise_frob_err_pct"]
            if mac_ckpt_hit and cached_hit:
                tag_s = f"(macro=ckpt+cache)"
            elif cached_hit:
                tag_s = f"(macro={row['cell_wall_sec']:.2f}s+cache)"
            else:
                tag_s = f"({row['cell_wall_sec']:.2f}s)"
            print(
                f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | REGIME={row['regime_category']:<27} | "
                f"N={int(cell['N_dim']):<5d} | T_max={str(row['theoretical_T_max']):<6} | "
                f"DynErr={_fmt_pct(disp_dyn)} | NoiseErr={_fmt_pct(disp_noi)} | RetErr={_fmt_pct(row['return_pi_curve_l2_err_pct'])} "
                f"{tag_s}",
                flush=True,
            )

    # Build Contrast-Lines Index
    row_by_id = {r["cell_id"]: r for r in summary_rows}
    contrast_lines_report: List[Dict[str, Any]] = []
    for cl in contrast_lines:
        lid = str(cl["line_id"])
        matched = [cid for cid in cl.get("cell_ids", []) if cid in row_by_id]
        cl_rows = [row_by_id[cid] for cid in matched]
        dyn_vals = [r["pre_Tmax_dyn_l2_err_pct"] for r in cl_rows]
        dyn_clean = [v for v in dyn_vals if isinstance(v, (int, float)) and math.isfinite(v)]
        med_dyn = round(float(statistics.median(dyn_clean)), 4) if dyn_clean else None
        cl_entry = {
            "line_id": lid,
            "title": cl.get("title", lid),
            "varying_axis": cl.get("varying_axis", ""),
            "fixed_anchor": cl.get("fixed_anchor", ""),
            "primary_observable": cl.get("primary_observable", "w_norm"),
            "matched_cell_ids": matched,
            "median_dyn_l2_err_pct": med_dyn,
            "points": [
                {
                    "cell_id": r["cell_id"],
                    "regime_category": r["regime_category"],
                    "env": r["env"],
                    "feature": r["feature"],
                    "N_dim": r["N_dim"],
                    "gamma": r["gamma"],
                    "delta_m": r["delta_m"],
                    "sigma_pi": r["sigma_pi"],
                    "sigma_mu": r["sigma_mu"],
                    "batch_B": r["batch_B"],
                    "eta_w": r["eta_w"],
                    "eta_pi": r["eta_pi"],
                    "macro_kernel_mode": r["macro_kernel_mode"],
                    "eta_ratio_pi_over_w": r["eta_ratio_pi_over_w"],
                    "theoretical_T_max": r["theoretical_T_max"],
                    "valid_dyn_err_pct": r["pre_Tmax_dyn_l2_err_pct"],
                    "valid_noise_err_pct": r["pre_Tmax_noise_frob_err_pct"],
                    "valid_window_end_t": r["valid_window_end_t"],
                    "valid_window_reason": r["valid_window_reason"],
                    "valid_checkpoint_count": r["valid_checkpoint_count"],
                    "final_return_pi_micro": r["final_return_pi_micro"],
                    "final_return_pi_macro": r["final_return_pi_macro"],
                    "final_return_mu_micro": r["final_return_mu_micro"],
                    "final_return_mu_macro": r["final_return_mu_macro"],
                    "final_return_n": r["final_return_n"],
                }
                for r in cl_rows
            ],
        }
        contrast_lines_report.append(cl_entry)
        print(
            f"[{lid}] {len(matched)} curves | axis={cl_entry['varying_axis']} | median_dyn_err={_fmt_pct(med_dyn)}",
            flush=True,
        )

    if [r["cell_id"] for r in summary_rows] != [c["cell_id"] for c in cells] or len(curves_payload) != len(cells):
        raise ValueError("Missing, duplicated, or out-of-order grid cells")
    csv_all_path = out_dir / f"{args.config_id}_grid_all_conditions_metrics.csv"
    with csv_all_path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(summary_rows[0].keys()))
        writer.writeheader()
        writer.writerows(summary_rows)
    shutil.copyfile(csv_all_path, out_dir / f"{args.config_id}_grid_28conditions_metrics.csv")

    (out_dir / f"{args.config_id}_contrast_lines_index.json").write_text(
        json.dumps(_clean_for_json(contrast_lines_report), indent=2, ensure_ascii=False), encoding="utf-8"
    )

    def _med(rows_list: List[Dict[str, Any]], k: str) -> Optional[float]:
        vals = [r[k] for r in rows_list if isinstance(r.get(k), (int, float)) and math.isfinite(r[k])]
        return round(float(statistics.median(vals)), 4) if vals else None

    def _pctl(rows_list: List[Dict[str, Any]], k: str, q: float) -> Optional[float]:
        vals = sorted(float(r[k]) for r in rows_list if isinstance(r.get(k), (int, float)) and math.isfinite(r[k]))
        if not vals:
            return None
        if len(vals) == 1:
            return round(vals[0], 4)
        pos = q * (len(vals) - 1)
        lo = int(math.floor(pos))
        hi = min(len(vals) - 1, lo + 1)
        frac = pos - lo
        return round(vals[lo] * (1.0 - frac) + vals[hi] * frac, 4)

    def _maxv(rows_list: List[Dict[str, Any]], k: str) -> Optional[float]:
        vals = [float(r[k]) for r in rows_list if isinstance(r.get(k), (int, float)) and math.isfinite(r[k])]
        return round(max(vals), 4) if vals else None

    ef_sub = [r for r in summary_rows if r["suite_id"] == "S1_EnvFeature_4x4"]
    ef_c2_sub = [r for r in ef_sub if r["regime_category"] == "HIGH_N_GLOBAL_C2"]
    high_n_c2_sub = [r for r in summary_rows if r["regime_category"] == "HIGH_N_GLOBAL_C2"]
    super_or_pole_sub = [r for r in summary_rows if has_finite_window_or_pole(r)]
    low_dim_sub = [r for r in summary_rows if r["regime_category"] == "LOW_DIM_FINITE_N"]
    low_dim_matched = [r for r in low_dim_sub if r["macro_kernel_mode"] == "matched_gram"]
    timescale_sub = [r for r in summary_rows if r["regime_category"] == "STEPSIZE_TIMESCALE_STRESS"]

    suite_summaries = []
    for sm in suite_manifests:
        sid = sm["suite_id"]
        sub_s = [r for r in summary_rows if r["suite_id"] == sid]
        suite_summaries.append({
            **sm,
            "median_pre_Tmax_dyn_err_pct": _med(sub_s, "pre_Tmax_dyn_l2_err_pct"),
            "median_pre_Tmax_noise_err_pct": _med(sub_s, "pre_Tmax_noise_frob_err_pct"),
            "median_full_field_dyn_err_pct": _med(sub_s, "full_T1000_field_dyn_l2_err_pct"),
            "median_return_l2_err_pct": _med(sub_s, "return_pi_curve_l2_err_pct"),
        })

    stage4_gpu_wall = round(time.monotonic() - t_wall0, 3)
    master_report = _clean_for_json({
        "config_id": args.config_id,
        "grid_version": grid_cfg.get("grid_version", "2.0.0"),
        "plots_deferred": args.defer_plots,
        "grid_sha256": grid_sha256,
        "macro_code_sha256": disk_macro_sha,
        "micro_code_sha256": disk_micro_sha,
        "runner_sha256": _sha256_file(Path(__file__)),
        "execution_mode": "macro-and-merge" if use_full_cache else "full",
        "cell_workers": eff_workers,
        "gpu_device": gpu_name,
        "cuda_memory_fraction_per_worker": memory_limit,
        "cuda_peak_allocated_bytes": int(torch.cuda.max_memory_allocated(0)) if device_str == "cuda" and eff_workers == 1 else None,
        "pytorch_version": torch.__version__,
        "cuda_runtime": torch.version.cuda,
        "return_protocol": "J1000_uniform_gamma_0.995",
        "comparison_protocol": "full_state_same_outer_step_v2",
        "total_grid_conditions": len(summary_rows),
        "total_suites": len(suite_manifests),
        "total_contrast_lines": len(contrast_lines_report),
        "precomputed_micro_mc_wall_seconds": precomputed_micro_wall,
        "total_gpu_wall_seconds": stage4_gpu_wall,
        "combined_micro_plus_macro_gpu_seconds": (
            round(stage4_gpu_wall + precomputed_micro_wall, 3)
            if precomputed_micro_wall is not None
            else stage4_gpu_wall
        ),
        "aggregate_metrics": {
            "no_checkpoint_in_window": sum(r["valid_checkpoint_count"] == 0 for r in summary_rows),
            "no_return_in_window": sum(r["valid_return_count"] == 0 for r in summary_rows),
            "micro_numerical_failures": sum(r["numerical_overflow_t"] is not None for r in summary_rows),
            "macro_numerical_failures": sum(r["macro_numerical_overflow_t"] is not None for r in summary_rows),
            "env_feature_4x4_median_dyn_l2_err_pct": _med(ef_sub, "pre_Tmax_dyn_l2_err_pct"),
            "env_feature_4x4_p95_dyn_l2_err_pct": _pctl(ef_sub, "pre_Tmax_dyn_l2_err_pct", 0.95),
            "env_feature_4x4_max_dyn_l2_err_pct": _maxv(ef_sub, "pre_Tmax_dyn_l2_err_pct"),
            "env_feature_4x4_c2_max_dyn_l2_err_pct": _maxv(ef_c2_sub, "pre_Tmax_dyn_l2_err_pct"),
            "env_feature_4x4_median_noise_full_matrix_err_pct": _med(ef_sub, "pre_Tmax_noise_frob_err_pct"),
            "env_feature_4x4_p95_noise_full_matrix_err_pct": _pctl(ef_sub, "pre_Tmax_noise_frob_err_pct", 0.95),
            "env_feature_4x4_max_noise_full_matrix_err_pct": _maxv(ef_sub, "pre_Tmax_noise_frob_err_pct"),
            "env_feature_4x4_c2_max_noise_full_matrix_err_pct": _maxv(ef_c2_sub, "pre_Tmax_noise_frob_err_pct"),
            "env_feature_4x4_c2_max_noise_excess_over_mc_pct": _maxv(ef_c2_sub, "full_T1000_noise_excess_over_mc_pct"),
            "env_feature_4x4_median_w_norm_l2_err_pct": _med(ef_sub, "w_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_w_rms_l2_err_pct": _med(ef_sub, "w_rms_curve_l2_err_pct"),
            "env_feature_4x4_median_theta_norm_l2_err_pct": _med(ef_sub, "theta_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_theta_rms_l2_err_pct": _med(ef_sub, "theta_rms_curve_l2_err_pct"),
            "env_feature_4x4_median_eta_norm_l2_err_pct": _med(ef_sub, "eta_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_exact_norm_l2_err_pct": _med(ef_sub, "exact_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_return_l2_err_pct": _med(ef_sub, "return_pi_curve_l2_err_pct"),
            "c2_satisfied_cells_count": len(high_n_c2_sub),
            "c2_satisfied_median_dyn_l2_err_pct": _med(high_n_c2_sub, "pre_Tmax_dyn_l2_err_pct"),
            "c2_satisfied_p95_dyn_l2_err_pct": _pctl(high_n_c2_sub, "pre_Tmax_dyn_l2_err_pct", 0.95),
            "c2_satisfied_max_dyn_l2_err_pct": _maxv(high_n_c2_sub, "pre_Tmax_dyn_l2_err_pct"),
            "c2_satisfied_median_noise_full_matrix_err_pct": _med(high_n_c2_sub, "pre_Tmax_noise_frob_err_pct"),
            "c2_satisfied_p95_noise_full_matrix_err_pct": _pctl(high_n_c2_sub, "pre_Tmax_noise_frob_err_pct", 0.95),
            "c2_satisfied_p95_noise_excess_over_mc_pct": _pctl(high_n_c2_sub, "full_T1000_noise_excess_over_mc_pct", 0.95),
            "c2_satisfied_max_noise_full_matrix_err_pct": _maxv(high_n_c2_sub, "pre_Tmax_noise_frob_err_pct"),
            "c2_satisfied_median_theta_norm_l2_err_pct": _med(high_n_c2_sub, "theta_norm_curve_l2_err_pct"),
            "c2_satisfied_median_theta_rms_l2_err_pct": _med(high_n_c2_sub, "theta_rms_curve_l2_err_pct"),
            "c2_satisfied_max_norm_order_ratio": _maxv(high_n_c2_sub, "valid_window_norm_order_ratio"),
            "global_valid_window_max_norm_order_ratio": _maxv(
                summary_rows, "valid_window_norm_order_ratio"
            ),
            "c2_violated_or_finite_Tmax_cells_count": len(super_or_pole_sub),
            "c2_violated_pre_Tmax_median_dyn_l2_err_pct": _med(super_or_pole_sub, "pre_Tmax_dyn_l2_err_pct"),
            "c2_violated_pre_Tmax_median_noise_full_matrix_err_pct": _med(super_or_pole_sub, "pre_Tmax_noise_frob_err_pct"),
            "supercritical_or_pole_full_T1000_median_field_dyn_l2_err_pct": _med(
                super_or_pole_sub, "full_T1000_field_dyn_l2_err_pct"),
            "supercritical_or_pole_full_T1000_field_cells_count": sum(
                r["full_T1000_field_dyn_l2_err_pct"] is not None for r in super_or_pole_sub),
            "timescale_stress_cells_count": len(timescale_sub),
            "timescale_stress_median_dyn_err_pct": _med(timescale_sub, "pre_Tmax_dyn_l2_err_pct"),
            "timescale_stress_max_norm_order_ratio": _maxv(timescale_sub, "valid_window_norm_order_ratio"),
            "low_dim_cells_count": len(low_dim_sub),
            "low_dim_matched_gram_median_dyn_err_pct": _med(low_dim_matched, "full_T1000_dyn_l2_err_pct"),
            "contrast_lines_evaluated_count": len(contrast_lines_report),
        },
        "suite_summaries": suite_summaries,
        "contrast_lines": contrast_lines_report,
        "conditions": summary_rows,
    })

    (out_dir / f"{args.config_id}_master_compute_summary.json").write_text(
        json.dumps(master_report, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    curves_json_bytes = json.dumps(_clean_for_json(curves_payload), ensure_ascii=False).encode("utf-8")
    with gzip.open(out_dir / f"{args.config_id}_macro_micro_averaged_curves.json.gz", "wb", compresslevel=6) as gz_f:
        gz_f.write(curves_json_bytes)
    legacy_raw_curves = out_dir / f"{args.config_id}_macro_micro_averaged_curves.json"
    if legacy_raw_curves.exists():
        legacy_raw_curves.unlink()
    if not args.defer_plots:
        _try_render_plots(out_dir, args.config_id, summary_rows, curves_payload, contrast_lines_report)
    print(
        f"=== [{args.config_id}] ALL {len(summary_rows)} GPU CONDITIONS & {len(contrast_lines_report)} CONTRAST LINES COMPLETED IN {master_report['total_gpu_wall_seconds']}s ===",
        flush=True,
    )


if __name__ == "__main__":
    try:
        main()
    except RuntimeError as exc:
        if "out of memory" in str(exc).lower():
            raise RuntimeError("GPU grid aborted after memory exhaustion. No reduced-size or CPU retry.") from exc
        raise
