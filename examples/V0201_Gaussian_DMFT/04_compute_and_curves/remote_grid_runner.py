#!/usr/bin/env python3
"""
GPU Matrix-Grid & Contrast-Line Runner (`remote_grid_runner.py`, v3.2).

Supports three execution modes for pipelined multi-agent derivation + multi-config GPU sharing:
  1. `--mode full` (default): Runs both `micro_mc_impl` (10,000 trajectories, N=10,000) and
     `macro_dmft_impl` across all 104 conditions, aggregates `CL01..CL16`, and renders plots.
  2. `--mode micro-only`: Launched asynchronously right after Stage-1 microscopic equations
     are certified (before `macro_dmft_impl.py` even exists!). Runs ONLY `micro_mc_impl`
     across all 104 conditions and atomically caches the CPU moment/curve dictionary to
     `--micro-cache` with cryptographic SHA-256 verification of `micro_mc_impl.py` and
     `deadly_triad_grid.json`.
  3. `--mode macro-and-merge`: Launched in Stage 4 after `macro_dmft_impl.py` passes local
     5-layer & Pre-SSH consistency gatekeepers. Verifies and loads `--micro-cache`, runs ONLY
     `macro_dmft_impl` on the GPU, merges with the cached 10k-MC results, evaluates all L2 /
     Frobenius errors and `CL01..CL16` contrast lines, and renders both PNG figures.

Also supports `--cell-workers K` using a zero-`SemLock`, zero-`/dev/shm` round-robin
`subprocess.Popen` shard pool on GPU (with bounded OpenMP/BLAS threads) so multiple cells
and multiple configurations (`V0001..V0005+`) saturate GPU SMs concurrently without thread
thrashing, POSIX semaphore permission errors, `/dev/shm` exhaustion, data races, or seed
non-determinism.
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

    return cells, suite_manifests, contrast_lines


def _resolve_sector_grams(
    n_sec: int,
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    sector_gram_roles: Optional[Sequence[str]] = None,
) -> List[torch.Tensor]:
    if sector_gram_roles is not None and len(sector_gram_roles) == n_sec:
        return [K_phi if str(r) == "phi" else K_psi for r in sector_gram_roles]
    roles = ["phi"] + ["psi"] * max(0, n_sec - 1)
    return [K_phi if r == "phi" else K_psi for r in roles]


def gram_param_dyn_l2_err_pct(
    cbar_mac: torch.Tensor,
    cbar_mic: torch.Tensor,
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    sector_gram_roles: Optional[Sequence[str]] = None,
) -> float:
    n_sec = min(cbar_mac.shape[0], cbar_mic.shape[0]) // S
    grams = _resolve_sector_grams(n_sec, K_phi, K_psi, sector_gram_roles)
    dc = cbar_mac[: n_sec * S] - cbar_mic[: n_sec * S]
    num2 = sum(float((dc[i * S : (i + 1) * S] @ grams[i] @ dc[i * S : (i + 1) * S]).item()) for i in range(n_sec))
    den2 = sum(
        float((cbar_mic[i * S : (i + 1) * S] @ grams[i] @ cbar_mic[i * S : (i + 1) * S]).item()) for i in range(n_sec)
    )
    if not math.isfinite(num2) or not math.isfinite(den2) or den2 <= 1e-30:
        return 0.0
    return 100.0 * math.sqrt(max(0.0, num2)) / math.sqrt(den2)


def gram_param_noise_frob_err_pct(
    Vc_mac: torch.Tensor,
    Vc_mic: torch.Tensor,
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    sector_gram_roles: Optional[Sequence[str]] = None,
) -> float:
    n_sec = min(Vc_mac.shape[0], Vc_mic.shape[0]) // S
    grams = _resolve_sector_grams(n_sec, K_phi, K_psi, sector_gram_roles)

    def frob2(A: torch.Tensor) -> float:
        tot = 0.0
        for i in range(n_sec):
            Ki = grams[i]
            r0, r1 = i * S, (i + 1) * S
            for j in range(n_sec):
                Kj = grams[j]
                blk = A[r0:r1, j * S : (j + 1) * S]
                tot += float(torch.sum((Ki @ blk) * (blk @ Kj)).item())
        return max(0.0, tot)

    D_eff = n_sec * S
    den2 = frob2(Vc_mic[:D_eff, :D_eff])
    num2 = frob2(Vc_mac[:D_eff, :D_eff] - Vc_mic[:D_eff, :D_eff])
    if not math.isfinite(den2) or not math.isfinite(num2) or den2 <= 1e-30:
        return 0.0
    return 100.0 * math.sqrt(num2) / math.sqrt(den2)


def field_space_dyn_l2_err_pct(
    ck_mac: Dict[str, Any],
    ck_mic: Dict[str, Any],
    K_phi_mac: torch.Tensor,
    K_psi_mac: torch.Tensor,
    K_phi_mic: torch.Tensor,
    K_psi_mic: torch.Tensor,
) -> float:
    if "ubar" in ck_mac:
        u_mac = ck_mac["ubar"]
    else:
        n_s = ck_mac["cbar"].shape[0] // S
        gs_mac = _resolve_sector_grams(n_s, K_phi_mac, K_psi_mac, ck_mac.get("sector_gram_roles"))
        u_mac = torch.cat([gs_mac[i] @ ck_mac["cbar"][i * S : (i + 1) * S] for i in range(n_s)], dim=0)
    if "ubar" in ck_mic:
        u_mic = ck_mic["ubar"]
    else:
        n_s = ck_mic["cbar"].shape[0] // S
        gs_mic = _resolve_sector_grams(n_s, K_phi_mic, K_psi_mic, ck_mic.get("sector_gram_roles"))
        u_mic = torch.cat([gs_mic[i] @ ck_mic["cbar"][i * S : (i + 1) * S] for i in range(n_s)], dim=0)
    d_min = min(u_mac.shape[0], u_mic.shape[0])
    den = float(torch.linalg.norm(u_mic[:d_min]).item())
    num = float(torch.linalg.norm(u_mac[:d_min] - u_mic[:d_min]).item())
    if not math.isfinite(den) or not math.isfinite(num) or den <= 1e-30:
        return 0.0
    return 100.0 * num / den


def field_space_noise_frob_err_pct(
    ck_mac: Dict[str, Any],
    ck_mic: Dict[str, Any],
    K_phi_mac: torch.Tensor,
    K_psi_mac: torch.Tensor,
    K_phi_mic: torch.Tensor,
    K_psi_mic: torch.Tensor,
) -> float:
    if "Vu" in ck_mac:
        Vu_mac = ck_mac["Vu"]
    else:
        n_s = ck_mac["Vc"].shape[0] // S
        Kb_mac = torch.block_diag(*_resolve_sector_grams(n_s, K_phi_mac, K_psi_mac, ck_mac.get("sector_gram_roles")))
        Vu_mac = Kb_mac @ ck_mac["Vc"][: n_s * S, : n_s * S] @ Kb_mac
    if "Vu" in ck_mic:
        Vu_mic = ck_mic["Vu"]
    else:
        n_s = ck_mic["Vc"].shape[0] // S
        Kb_mic = torch.block_diag(*_resolve_sector_grams(n_s, K_phi_mic, K_psi_mic, ck_mic.get("sector_gram_roles")))
        Vu_mic = Kb_mic @ ck_mic["Vc"][: n_s * S, : n_s * S] @ Kb_mic
    d_min = min(Vu_mac.shape[0], Vu_mic.shape[0])
    den = float(torch.linalg.norm(Vu_mic[:d_min, :d_min]).item())
    num = float(torch.linalg.norm(Vu_mac[:d_min, :d_min] - Vu_mic[:d_min, :d_min]).item())
    if not math.isfinite(den) or not math.isfinite(num) or den <= 1e-30:
        return 0.0
    return 100.0 * num / den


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
        a = mpt.get(key)
        b = mac_by_n[n].get(key)
        if isinstance(a, (int, float)) and isinstance(b, (int, float)) and math.isfinite(a) and math.isfinite(b):
            pairs.append((float(a), float(b)))
    if not pairs:
        return None
    den = math.sqrt(sum(a * a for a, _ in pairs))
    if den <= 1e-30:
        return 0.0
    num = math.sqrt(sum((b - a) ** 2 for a, b in pairs))
    return 100.0 * num / den


def _compute_dynamic_m2_crossing(
    cell: Dict[str, Any],
    theory_c2: Dict[str, Any],
    mac_res: Dict[str, Any],
) -> Tuple[Optional[float], Optional[int]]:
    """
    Evaluates real-time dynamic Mellin second moment `M_n(2)` along the macroscopic trajectory
    for emphatic-trace configurations (`has_trace` and non-mixture behavior) to accurately
    detect cells that satisfy `M_0(2) < 1` at the origin yet dynamically cross the `C^2`
    boundary `M_n(2) >= 1` as `(m_{pi,n} - m_{mu,n})^2` and `v_{s,n}` grow during training.
    """
    mac_mod = _get_macro_mod()
    has_trace = "trace" in (getattr(mac_mod, "KC_MODE", ""), getattr(mac_mod, "KA_MODE", ""))
    beh = getattr(mac_mod, "BEHAVIOR_MODE", "A")
    if (not has_trace) or beh == "B":
        return theory_c2.get("M2_mellin"), None

    d2 = float(theory_c2.get("D_2", 0.0))
    if d2 <= 1e-12:
        return float("inf"), 0

    gamma = max(float(cell["gamma"]), 1e-12)
    sig_pi = float(cell["sigma_pi"])
    sig_mu = float(cell["sigma_mu"])
    dm0 = abs(float(cell["delta_m"]))

    max_m2 = float(theory_c2.get("M2_mellin") or 0.0)
    cross_t: Optional[int] = 0 if max_m2 >= 1.0 else None

    for pt in mac_res.get("curve", []):
        if beh in ("T", "D"):
            log_m2 = float(pt["tracked_log_m2"])
            max_m2 = max(max_m2, math.exp(min(log_m2, 80.0)))
            if cross_t is None and log_m2 >= 0.0:
                cross_t = int(pt["t"])
            continue
        v_s = max(0.0, float(pt.get("max_vs", 0.0) or 0.0))
        cutoff = d2 - 2.0 * v_s
        if cutoff <= 1e-9:
            max_m2 = float("inf")
            if cross_t is None:
                cross_t = int(pt["t"])
            break
        # Estimate typical policy-behavior mean gap from field RMS + baseline offset
        th_rms = float(pt.get("theta_rms", 0.0) or 0.0)
        gap_est = dm0 + 0.35 * th_rms
        log_m2 = (
            2.0 * math.log(gamma)
            + 2.0 * math.log(sig_mu)
            - math.log(sig_pi)
            - 0.5 * math.log(cutoff)
            + (gap_est * gap_est) / cutoff
        )
        m2_dyn = math.exp(min(log_m2, 80.0))
        if m2_dyn > max_m2:
            max_m2 = m2_dyn
        if cross_t is None and m2_dyn >= 1.0:
            cross_t = int(pt["t"])
    return max_m2, cross_t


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
    if cell.get("timescale_stress", False) or online_kesten_stress or mic_res.get("numerical_overflow_t") is not None:
        return "STEPSIZE_TIMESCALE_STRESS"
    if dyn_c2_cross_t is not None and dyn_c2_cross_t > 0:
        return "DYNAMIC_C2_CROSSING_SUPERCRIT"
    if mac_res.get("macro_pole_cross_t") is not None or mic_res.get("empirical_breakdown_t") is not None:
        return "DYNAMIC_GAUSS_POLE"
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
            axes[0, 0].bar([x - 0.18 for x in xs], [r["pre_Tmax_dyn_l2_err_pct"] or 0.0 for r in env_rows], width=0.35, label="Dynamics L2 Err (%)", color="#1f77b4")
            axes[0, 0].bar([x + 0.18 for x in xs], [r["pre_Tmax_noise_frob_err_pct"] or 0.0 for r in env_rows], width=0.35, label="Full Multi-Sector Noise Frob (%)", color="#d62728")
            axes[0, 0].set_xticks(xs)
            axes[0, 0].set_xticklabels(labels, rotation=45, ha="right", fontsize=8)
            axes[0, 0].set_ylabel("Relative Error (%)")
            axes[0, 0].set_title(f"{config_id}: S1 4 Envs x 4 Features Global-C2 Accuracy")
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
            "STEPSIZE_TIMESCALE_STRESS",
            "LOW_DIM_FINITE_N",
        ]
        reg_labels, reg_dyn, reg_noi = [], [], []
        for rg in reg_order:
            sub = [r for r in summary_rows if r["regime_category"] == rg]
            if not sub:
                continue
            d_vals = [
                r["pre_Tmax_dyn_l2_err_pct"] if r["pre_Tmax_dyn_l2_err_pct"] is not None else r["full_T1000_field_dyn_l2_err_pct"]
                for r in sub
            ]
            n_vals = [
                r["pre_Tmax_noise_frob_err_pct"] if r["pre_Tmax_noise_frob_err_pct"] is not None else r["full_T1000_field_noise_frob_err_pct"]
                for r in sub
            ]
            d_clean = [v for v in d_vals if isinstance(v, (int, float)) and math.isfinite(v)]
            n_clean = [v for v in n_vals if isinstance(v, (int, float)) and math.isfinite(v)]
            reg_labels.append(f"{rg.replace('_FINITE_TMAX', '').replace('HIGH_N_', '')}\n(n={len(sub)})")
            reg_dyn.append(float(statistics.median(d_clean)) if d_clean else 0.0)
            reg_noi.append(float(statistics.median(n_clean)) if n_clean else 0.0)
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
            f_dyn = [max(r["full_T1000_field_dyn_l2_err_pct"] or 1e-3, 1e-3) for r in inf_rows]
            f_noi = [max(r["full_T1000_field_noise_frob_err_pct"] or 1e-3, 1e-3) for r in inf_rows]
            axes[1, 1].loglog(ns, f_dyn, "o-", lw=2.0, color="#1f77b4", label="Field Mean L2 vs N->inf DMFT")
            axes[1, 1].loglog(ns, f_noi, "s--", lw=1.8, color="#d62728", label="Field Noise Frob vs N->inf DMFT")
            ref_scale = f_dyn[0] * math.sqrt(float(ns[0]))
            axes[1, 1].loglog(ns, [ref_scale / math.sqrt(float(n_v)) for n_v in ns], ":", lw=1.5, color="#555555", label="Theoretical O(1/sqrt(N)) Slope")
            axes[1, 1].set_xlabel("Feature Dimension N (Log Scale)")
            axes[1, 1].set_ylabel("Error vs Infinite-Width Limit (%)")
            axes[1, 1].set_title(f"{config_id}: S7a Thermodynamic 1/sqrt(N) Scaling Law")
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
                for c_i, cid in enumerate(cl_item.get("matched_cell_ids", [])):
                    if cid not in curves_payload:
                        continue
                    cd = curves_payload[cid]
                    mic_c = cd["micro_averaged_curve"]
                    mac_c = cd["macro_dmft_curve"]
                    col = palette[c_i % len(palette)]
                    short_tag = cid.split("_", 2)[-1]
                    ys_mic = [p.get(obs_key, 0.0) for p in mic_c]
                    ys_mac = [p.get(obs_key, 0.0) for p in mac_c]
                    ax.plot([p["t"] for p in mic_c], ys_mic, color=col, lw=1.6, label=short_tag)
                    ax.plot([p["t"] for p in mac_c], ys_mac, color=col, lw=1.4, ls="--", alpha=0.88)
                lid_short = cl_item["line_id"].split("_")[0]
                ax.set_title(f"{lid_short} ({cl_item['varying_axis']}) -> {obs_key}", fontsize=9.5)
                ax.set_xlabel("Step t", fontsize=8)
                ax.set_ylabel(obs_key, fontsize=8)
                ax.legend(fontsize=6.2, ncol=2)

            for extra_ax in flat_axes[len(contrast_lines_report):]:
                extra_ax.axis("off")

            fig2.suptitle(
                f"{config_id}: {n_cl} Orthogonal Contrast Lines (Solid = 10k-Trajectory Micro MC, Dashed = Macro DMFT)",
                fontsize=12.5,
                y=1.01,
            )
            fig2.tight_layout()
            fig2.savefig(out_dir / f"{config_id}_contrast_lines_panels.png", dpi=190, bbox_inches="tight")
            plt.close(fig2)
    except Exception as exc:
        print(f"[Plot Warning] {exc}", flush=True)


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
    sec_roles = mic_res.get("sector_gram_roles")

    theory_c2 = mac_res["theory_c2"]
    innate_pole = bool(theory_c2.get("innate_gauss_pole", False))
    t_max_theory = mac_res["theoretical_T_max"]
    emp_brk_t = mic_res.get("empirical_breakdown_t")
    max_dyn_m2, dyn_c2_cross_t = _compute_dynamic_m2_crossing(cell, theory_c2, mac_res)
    if t_max_theory is None and dyn_c2_cross_t is not None and dyn_c2_cross_t > 0:
        t_max_theory = float(dyn_c2_cross_t)
    regime_cat = classify_regime_category(cell, theory_c2, mac_res, mic_res, dyn_c2_cross_t=dyn_c2_cross_t)

    shared_cks = sorted([n for n in mic_res["checkpoints"].keys() if n > 0 and n in mac_res["checkpoints"]])

    if innate_pole or (t_max_theory is not None and t_max_theory <= 0.0):
        pre_cks: List[int] = []
        curve_cap_t: Optional[float] = None
    else:
        cap_candidates: List[float] = [float(T_cell)]
        if t_max_theory is not None and math.isfinite(float(t_max_theory)):
            if mac_res["macro_pole_cross_t"] is not None:
                cap_candidates.append(max(float(cell["batch_B"]), float(t_max_theory) - float(cell["batch_B"])))
            else:
                cap_candidates.append(float(t_max_theory))
        if emp_brk_t is not None and math.isfinite(float(emp_brk_t)):
            cap_candidates.append(max(float(cell["batch_B"]), float(emp_brk_t) - float(cell["batch_B"])))
        curve_cap_t = min(cap_candidates)
        pre_cks = [n for n in shared_cks if n * cell["batch_B"] <= max(curve_cap_t, float(cell["batch_B"]))]
        if not pre_cks and shared_cks:
            pre_cks = [shared_cks[0]]

    def _eval_dyn_err(n_idx: int) -> float:
        ck_m = mac_res["checkpoints"][n_idx]
        ck_i = mic_res["checkpoints"][n_idx]
        roles_n = ck_i.get("sector_gram_roles") or sec_roles
        if matched_basis:
            return gram_param_dyn_l2_err_pct(ck_m["cbar"], ck_i["cbar"], K_phi_mic, K_psi_mic, roles_n)
        return field_space_dyn_l2_err_pct(ck_m, ck_i, K_phi_mac, K_psi_mac, K_phi_mic, K_psi_mic)

    def _eval_noi_err(n_idx: int) -> float:
        ck_m = mac_res["checkpoints"][n_idx]
        ck_i = mic_res["checkpoints"][n_idx]
        roles_n = ck_i.get("sector_gram_roles") or sec_roles
        if matched_basis:
            return gram_param_noise_frob_err_pct(ck_m["Vc"], ck_i["Vc"], K_phi_mic, K_psi_mic, roles_n)
        return field_space_noise_frob_err_pct(ck_m, ck_i, K_phi_mac, K_psi_mac, K_phi_mic, K_psi_mic)

    dyn_errs_pre = [_eval_dyn_err(n) for n in pre_cks]
    noi_errs_pre = [_eval_noi_err(n) for n in pre_cks]
    dyn_errs_full = [_eval_dyn_err(n) for n in shared_cks]
    noi_errs_full = [_eval_noi_err(n) for n in shared_cks]

    field_dyn_full = [
        field_space_dyn_l2_err_pct(
            mac_res["checkpoints"][n], mic_res["checkpoints"][n], K_phi_mac, K_psi_mac, K_phi_mic, K_psi_mic
        )
        for n in shared_cks
    ]
    field_noi_full = [
        field_space_noise_frob_err_pct(
            mac_res["checkpoints"][n], mic_res["checkpoints"][n], K_phi_mac, K_psi_mac, K_phi_mic, K_psi_mic
        )
        for n in shared_cks
    ]

    eff_curve_cap = curve_cap_t if curve_cap_t is not None else float(T_cell)
    w_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "w_norm", max_t=eff_curve_cap)
    w_rms_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "w_rms", max_t=eff_curve_cap)
    th_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "theta_norm", max_t=eff_curve_cap)
    th_rms_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "theta_rms", max_t=eff_curve_cap)
    ret_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "return_pi", max_t=eff_curve_cap)
    mu_ret_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "return_mu", max_t=eff_curve_cap)
    y_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "y_norm", max_t=eff_curve_cap)
    eta_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "eta_norm", max_t=eff_curve_cap)
    ex_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "exact_norm", max_t=eff_curve_cap)
    tr_l2 = curve_l2_rel_err_pct(mic_res["curve"], mac_res["curve"], "trace_norm", max_t=eff_curve_cap)

    mac_by_n = {pt["n"]: pt for pt in mac_res["curve"]}
    norm_order_ratio = 1.0
    for nkey in ("w_norm", "theta_norm"):
        valid_pairs: List[Tuple[float, float]] = []
        for mpt in mic_res["curve"]:
            n_step = mpt["n"]
            if n_step == 0 or n_step not in mac_by_n:
                continue
            if curve_cap_t is not None and mpt["t"] > curve_cap_t:
                continue
            vm = mpt.get(nkey)
            vd = mac_by_n[n_step].get(nkey)
            if isinstance(vm, (int, float)) and isinstance(vd, (int, float)):
                if not math.isfinite(vd) or not math.isfinite(vm):
                    norm_order_ratio = max(norm_order_ratio, 1.0e6)
                else:
                    valid_pairs.append((float(vm), float(vd)))
        if valid_pairs:
            peak_ref = max((min(a, b) for a, b in valid_pairs), default=0.0)
            eps_scale = max(0.1, 0.05 * max(peak_ref, 0.0))
            for vm_f, vd_f in valid_pairs:
                lo_n = max(min(vm_f, vd_f), 0.0)
                hi_n = max(max(vm_f, vd_f), 0.0)
                norm_order_ratio = max(norm_order_ratio, (hi_n + eps_scale) / (lo_n + eps_scale))

    max_split_pct = max(
        (
            float(pt.get("half_split_cov_discrepancy_pct", 0.0))
            for pt in mic_res["curve"]
            if math.isfinite(float(pt.get("half_split_cov_discrepancy_pct", 0.0)))
        ),
        default=0.0,
    )

    def _avg(lst: List[float]) -> Optional[float]:
        clean = [v for v in lst if math.isfinite(v)]
        return round(sum(clean) / float(len(clean)), 4) if clean else None

    # The last valid checkpoint can differ between arms after early termination.
    # Only compare returns evaluated at the same outer step.
    returns = ("return_pi", "return_mu")
    common = next((
        (m, mac_by_n[m["n"]]) for m in reversed(mic_res["curve"])
        if m["n"] in mac_by_n and m["t"] <= eff_curve_cap
        and all(row.get("return_evaluated", True)
                and all(isinstance(row.get(k), (float, int)) and math.isfinite(row[k])
                        for k in returns) for row in (m, mac_by_n[m["n"]]))
    ), None)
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
        "effective_gram_rank": mic_res.get("effective_gram_rank_phi", min(S, N_cell)),
        "gamma": cell["gamma"],
        "delta_m": cell["delta_m"],
        "sigma_pi": cell["sigma_pi"],
        "sigma_mu": cell["sigma_mu"],
        "batch_B": cell["batch_B"],
        "eta_w": cell["eta_w"],
        "eta_pi": cell["eta_pi"],
        "eta_ratio_pi_over_w": cell["eta_ratio_pi_over_w"],
        "T_horizon": T_cell,
        "D_2": round(theory_c2["D_2"], 6),
        "v_crit": round(theory_c2["v_crit"], 6) if math.isfinite(theory_c2["v_crit"]) else None,
        "pareto_p_pole": round(theory_c2["pareto_p_pole"], 5) if theory_c2.get("pareto_p_pole") is not None else None,
        "innate_gauss_pole": innate_pole,
        "M2_mellin": round(theory_c2["M2_mellin"], 6) if math.isfinite(theory_c2["M2_mellin"]) else None,
        "max_dynamic_M2": round(max_dyn_m2, 6) if (max_dyn_m2 is not None and math.isfinite(max_dyn_m2)) else None,
        "dynamic_c2_cross_t": dyn_c2_cross_t,
        "kesten_kappa": round(theory_c2["kesten_kappa"], 5) if theory_c2.get("kesten_kappa") is not None else None,
        "c2_satisfied_at_origin": bool(theory_c2["c2_satisfied_at_origin"]),
        "theoretical_T_max": round(t_max_theory, 2) if (t_max_theory is not None and math.isfinite(t_max_theory)) else None,
        "macro_pole_cross_t": mac_res["macro_pole_cross_t"],
        "empirical_mc_breakdown_t": mic_res["empirical_breakdown_t"],
        "max_mc_half_split_cov_pct": round(max_split_pct, 3),
        "valid_window_norm_order_ratio": round(norm_order_ratio, 4),
        "pre_Tmax_dyn_l2_err_pct": _avg(dyn_errs_pre),
        "pre_Tmax_noise_frob_err_pct": _avg(noi_errs_pre),
        "full_T1000_dyn_l2_err_pct": _avg(dyn_errs_full),
        "full_T1000_noise_frob_err_pct": _avg(noi_errs_full),
        "full_T1000_noise_excess_over_mc_pct": (
            round(max(0.0, float(_avg(noi_errs_full)) - 0.75 * max(0.0, float(max_split_pct))), 4)
            if _avg(noi_errs_full) is not None
            else None
        ),
        "full_T1000_field_dyn_l2_err_pct": _avg(field_dyn_full),
        "full_T1000_field_noise_frob_err_pct": _avg(field_noi_full),
        "w_norm_curve_l2_err_pct": round(w_l2, 4) if w_l2 is not None else None,
        "w_rms_curve_l2_err_pct": round(w_rms_l2, 4) if w_rms_l2 is not None else None,
        "theta_norm_curve_l2_err_pct": round(th_l2, 4) if th_l2 is not None else None,
        "theta_rms_curve_l2_err_pct": round(th_rms_l2, 4) if th_rms_l2 is not None else None,
        "return_pi_curve_l2_err_pct": round(ret_l2, 4) if ret_l2 is not None else None,
        "return_mu_curve_l2_err_pct": round(mu_ret_l2, 4) if mu_ret_l2 is not None else None,
        "y_norm_curve_l2_err_pct": round(y_l2, 4) if y_l2 is not None else None,
        "eta_norm_curve_l2_err_pct": round(eta_l2, 4) if eta_l2 is not None else None,
        "exact_norm_curve_l2_err_pct": round(ex_l2, 4) if ex_l2 is not None else None,
        "trace_norm_curve_l2_err_pct": round(tr_l2, 4) if tr_l2 is not None else None,
        "final_return_n": common[0]["n"] if common else None,
        **final_returns,
        "cell_wall_sec": round(wall_sec, 3),
    }
    curve_entry = {
        "meta": row,
        "micro_averaged_curve": mic_res["curve"],
        "macro_dmft_curve": mac_res["curve"],
    }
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

    eff_workers = max(1, min(int(args.cell_workers), len(cells), 8))
    gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU"

    micro_py_path = script_dir / "micro_mc_impl.py"
    disk_micro_sha = _sha256_file(micro_py_path) if micro_py_path.exists() else ""
    expected_micro_sha = args.micro_code_sha256 or disk_micro_sha

    active_procs: List[subprocess.Popen[str]] = []

    def _sig_handler(signum: int, _frame: Any) -> None:
        _terminate_shard_procs(active_procs)
        sys.exit(128 + signum)

    signal.signal(signal.SIGTERM, _sig_handler)
    signal.signal(signal.SIGHUP, _sig_handler)

    # =========================================================================
    # MODE 1: `--mode micro-only` (Post-Stage-1 Asynchronous Background Precompute)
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
                disp_dyn = row["pre_Tmax_dyn_l2_err_pct"] if row["pre_Tmax_dyn_l2_err_pct"] is not None else row["full_T1000_field_dyn_l2_err_pct"]
                disp_noi = row["pre_Tmax_noise_frob_err_pct"] if row["pre_Tmax_noise_frob_err_pct"] is not None else row["full_T1000_field_noise_frob_err_pct"]
                print(
                    f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | REGIME={row['regime_category']:<27} | "
                    f"N={int(cell['N_dim']):<5d} | T_max={str(row['theoretical_T_max']):<6} | "
                    f"DynErr={disp_dyn}% | NoiseErr={disp_noi}% | RetErr={row['return_pi_curve_l2_err_pct']}% "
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
                disp_dyn = row["pre_Tmax_dyn_l2_err_pct"] if row["pre_Tmax_dyn_l2_err_pct"] is not None else row["full_T1000_field_dyn_l2_err_pct"]
                disp_noi = row["pre_Tmax_noise_frob_err_pct"] if row["pre_Tmax_noise_frob_err_pct"] is not None else row["full_T1000_field_noise_frob_err_pct"]
                print(
                    f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | REGIME={row['regime_category']:<27} | "
                    f"N={int(cell['N_dim']):<5d} | T_max={str(row['theoretical_T_max']):<6} | "
                    f"DynErr={disp_dyn}% | NoiseErr={disp_noi}% | RetErr={row['return_pi_curve_l2_err_pct']}% "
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

            disp_dyn = row["pre_Tmax_dyn_l2_err_pct"] if row["pre_Tmax_dyn_l2_err_pct"] is not None else row["full_T1000_field_dyn_l2_err_pct"]
            disp_noi = row["pre_Tmax_noise_frob_err_pct"] if row["pre_Tmax_noise_frob_err_pct"] is not None else row["full_T1000_field_noise_frob_err_pct"]
            if mac_ckpt_hit and cached_hit:
                tag_s = f"(macro=ckpt+cache)"
            elif cached_hit:
                tag_s = f"(macro={row['cell_wall_sec']:.2f}s+cache)"
            else:
                tag_s = f"({row['cell_wall_sec']:.2f}s)"
            print(
                f"[{c_idx+1:03d}/{len(cells):03d}] {cell['cell_id']:<28} | REGIME={row['regime_category']:<27} | "
                f"N={int(cell['N_dim']):<5d} | T_max={str(row['theoretical_T_max']):<6} | "
                f"DynErr={disp_dyn}% | NoiseErr={disp_noi}% | RetErr={row['return_pi_curve_l2_err_pct']}% "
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
        dyn_vals = [
            (r["pre_Tmax_dyn_l2_err_pct"] if r["pre_Tmax_dyn_l2_err_pct"] is not None else r["full_T1000_field_dyn_l2_err_pct"])
            for r in cl_rows
        ]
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
                    "batch_B": r["batch_B"],
                    "eta_ratio_pi_over_w": r["eta_ratio_pi_over_w"],
                    "theoretical_T_max": r["theoretical_T_max"],
                    "valid_dyn_err_pct": (
                        r["pre_Tmax_dyn_l2_err_pct"]
                        if r["pre_Tmax_dyn_l2_err_pct"] is not None
                        else r["full_T1000_field_dyn_l2_err_pct"]
                    ),
                    "valid_noise_err_pct": (
                        r["pre_Tmax_noise_frob_err_pct"]
                        if r["pre_Tmax_noise_frob_err_pct"] is not None
                        else r["full_T1000_field_noise_frob_err_pct"]
                    ),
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
            f"[{lid}] {len(matched)} curves | axis={cl_entry['varying_axis']} | median_dyn_err={med_dyn}%",
            flush=True,
        )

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
    super_or_pole_sub = [
        r for r in summary_rows
        if r["regime_category"] in (
            "TRACE_SUPERCRIT_FINITE_TMAX",
            "DYNAMIC_C2_CROSSING_SUPERCRIT",
            "DYNAMIC_GAUSS_POLE",
            "INNATE_NARROW_MU_POLE",
        )
    ]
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
        "execution_mode": "macro-and-merge" if use_full_cache else "full",
        "cell_workers": eff_workers,
        "gpu_device": gpu_name,
        "pytorch_version": torch.__version__,
        "cuda_runtime": torch.version.cuda,
        "return_protocol": (
            "Normalized infinite-horizon return, cell discount, frozen policy"
            if all("return_evaluated" in curve[0] for entry in curves_payload.values()
                   for curve in (entry["micro_averaged_curve"], entry["macro_dmft_curve"]) if curve)
            else "Legacy return evaluation"
        ),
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
            "env_feature_4x4_median_dyn_l2_err_pct": _med(ef_sub, "pre_Tmax_dyn_l2_err_pct"),
            "env_feature_4x4_p95_dyn_l2_err_pct": _pctl(ef_sub, "pre_Tmax_dyn_l2_err_pct", 0.95),
            "env_feature_4x4_max_dyn_l2_err_pct": _maxv(ef_sub, "pre_Tmax_dyn_l2_err_pct"),
            "env_feature_4x4_c2_max_dyn_l2_err_pct": _maxv(ef_c2_sub, "full_T1000_dyn_l2_err_pct"),
            "env_feature_4x4_median_noise_30kx30k_err_pct": _med(ef_sub, "pre_Tmax_noise_frob_err_pct"),
            "env_feature_4x4_median_noise_full_matrix_err_pct": _med(ef_sub, "pre_Tmax_noise_frob_err_pct"),
            "env_feature_4x4_p95_noise_full_matrix_err_pct": _pctl(ef_sub, "pre_Tmax_noise_frob_err_pct", 0.95),
            "env_feature_4x4_max_noise_full_matrix_err_pct": _maxv(ef_sub, "pre_Tmax_noise_frob_err_pct"),
            "env_feature_4x4_c2_max_noise_full_matrix_err_pct": _maxv(ef_c2_sub, "full_T1000_noise_frob_err_pct"),
            "env_feature_4x4_c2_max_noise_excess_over_mc_pct": _maxv(ef_c2_sub, "full_T1000_noise_excess_over_mc_pct"),
            "env_feature_4x4_median_w_norm_l2_err_pct": _med(ef_sub, "w_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_w_rms_l2_err_pct": _med(ef_sub, "w_rms_curve_l2_err_pct"),
            "env_feature_4x4_median_theta_norm_l2_err_pct": _med(ef_sub, "theta_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_theta_rms_l2_err_pct": _med(ef_sub, "theta_rms_curve_l2_err_pct"),
            "env_feature_4x4_median_eta_norm_l2_err_pct": _med(ef_sub, "eta_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_exact_norm_l2_err_pct": _med(ef_sub, "exact_norm_curve_l2_err_pct"),
            "env_feature_4x4_median_return_l2_err_pct": _med(ef_sub, "return_pi_curve_l2_err_pct"),
            "c2_satisfied_cells_count": len(high_n_c2_sub),
            "c2_satisfied_median_dyn_l2_err_pct": _med(high_n_c2_sub, "full_T1000_dyn_l2_err_pct"),
            "c2_satisfied_p95_dyn_l2_err_pct": _pctl(high_n_c2_sub, "full_T1000_dyn_l2_err_pct", 0.95),
            "c2_satisfied_max_dyn_l2_err_pct": _maxv(high_n_c2_sub, "full_T1000_dyn_l2_err_pct"),
            "c2_satisfied_median_noise_30kx30k_err_pct": _med(high_n_c2_sub, "full_T1000_noise_frob_err_pct"),
            "c2_satisfied_median_noise_full_matrix_err_pct": _med(high_n_c2_sub, "full_T1000_noise_frob_err_pct"),
            "c2_satisfied_p95_noise_full_matrix_err_pct": _pctl(high_n_c2_sub, "full_T1000_noise_frob_err_pct", 0.95),
            "c2_satisfied_p95_noise_excess_over_mc_pct": _pctl(high_n_c2_sub, "full_T1000_noise_excess_over_mc_pct", 0.95),
            "c2_satisfied_max_noise_full_matrix_err_pct": _maxv(high_n_c2_sub, "full_T1000_noise_frob_err_pct"),
            "c2_satisfied_median_theta_norm_l2_err_pct": _med(high_n_c2_sub, "theta_norm_curve_l2_err_pct"),
            "c2_satisfied_median_theta_rms_l2_err_pct": _med(high_n_c2_sub, "theta_rms_curve_l2_err_pct"),
            "c2_satisfied_max_norm_order_ratio": _maxv(high_n_c2_sub, "valid_window_norm_order_ratio"),
            "global_valid_window_max_norm_order_ratio": _maxv(
                high_n_c2_sub + ef_sub, "valid_window_norm_order_ratio"
            ),
            "c2_violated_or_finite_Tmax_cells_count": len(super_or_pole_sub),
            "c2_violated_pre_Tmax_median_dyn_l2_err_pct": _med(super_or_pole_sub, "pre_Tmax_dyn_l2_err_pct"),
            "c2_violated_pre_Tmax_median_noise_30kx30k_err_pct": _med(super_or_pole_sub, "pre_Tmax_noise_frob_err_pct"),
            "quenched_post_pole_median_field_dyn_err_pct": _med(super_or_pole_sub, "full_T1000_field_dyn_l2_err_pct"),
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
    _try_render_plots(out_dir, args.config_id, summary_rows, curves_payload, contrast_lines_report)
    print(
        f"=== [{args.config_id}] ALL {len(summary_rows)} GPU CONDITIONS & {len(contrast_lines_report)} CONTRAST LINES COMPLETED IN {master_report['total_gpu_wall_seconds']}s ===",
        flush=True,
    )


if __name__ == "__main__":
    main()
