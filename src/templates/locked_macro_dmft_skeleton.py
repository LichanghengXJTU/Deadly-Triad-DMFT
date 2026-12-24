#!/usr/bin/env python3
"""
Locked High-Dimensional Macroscopic DMFT Solver Skeleton (`macro_dmft_impl.py`).

Implements the derived Macroscopic Dynamical Evolution Equation and Macroscopic Noise Matrix
Evolution Equation across all 1,584 linear-V Deadly-Triad RL configurations in PyTorch FP64 with optional Triton return evaluation
(ZERO `numpy` dependency — uses exact Golub-Welsch Gauss-Hermite eigendecomposition):
  - Route A (`GAUSSIAN_10_STEP`): Deterministic Closed Multi-Sector & Two-Phase Macroscopic DMFT
    (`ClosedGaussianMacroDMFT`) covering ALL non-trace configurations across:
      * `SAMPLING_MODE in ("I", "M", "T")` (Nonlinear batch-B law of total covariance for `I`;
        Two-Phase x 128-State Conditional Gaussian + B-Step Forward-Backward Markov Bridge for `M`/`T`),
      * `KC_MODE, KA_MODE in ("unit", "fixed", "exact", "learned")` (including dynamic per-step
        analytical occupancy `f_n^*(s)` and 4-sector learned `eta_n` covariance blocks),
      * `SOLVER_MODE in ("TD", "G2", "TC")` and `BEHAVIOR_MODE in ("A", "B", "T", "D")`,
      * Gaussian gap-variance diagnostics with separate numerical failure reporting.
  - Route B (`NGQ_11_STEP`): Non-Gaussian Single-Site Functional Measure Pushforward
    Each particle draws one path. For the equal-weight transport measure,
    E[nu_{n+1}^{(Q)} | (z_{n,q},s_{n,q})_{q=1}^Q] = T_{n,B}^* nu_n^{(Q)}.
    The finite-ensemble weights w_{n,q}^{(R)} apply to observables, including
    the Bessel-corrected noise matrix. They do not change the next batch's particles.

Strictly isolated from `micro_mc_impl.py` (zero shared state, zero sample exchange).
"""
from __future__ import annotations

import math
import time
from typing import Any, Dict, List, Optional, Tuple

import torch

S = 128
RESET = 0.005
RETURN_GAMMA = 0.995
RETURN_HORIZON = 1000
MARKOV_NODES_PER_STATE = 4
INV_SQRT2 = 0.70710678118654752440
FEATURE_MASTER_SEED = 20261119
ENV_NAMES = ("E1", "E2", "E3+", "E3-")
FEAT_KINDS = ("G", "K", "H", "S")
STATES_CPU = -1.0 + (2.0 * torch.arange(S, dtype=torch.float64) + 1.0) / float(S)
U_PLUS_CPU = (1.0 + 0.8 * STATES_CPU) / float(S)
U_MINUS_CPU = (1.0 - 0.8 * STATES_CPU) / float(S)

# === BEGIN_MACRO_CONFIG_CONSTANTS ===
CONFIG_ID = "__CONFIG_ID__"
DMFT_ROUTE = "__DMFT_ROUTE__"       # "GAUSSIAN_10_STEP" or "NGQ_11_STEP"
OBJECTIVE_MODE = "__OBJECTIVE__"    # "J" or "B"
SOLVER_MODE = "__SOLVER__"          # "TD", "G2", "TC"
BEHAVIOR_MODE = "__BEHAVIOR__"      # "A", "B", "T", "D"
SAMPLING_MODE = "__SAMPLING__"      # "I", "M", "T"
KC_MODE = "__KC__"                  # "unit", "fixed", "exact", "trace", "learned"
KA_MODE = "__KA__"                  # "unit", "fixed", "exact", "trace", "learned"
# === END_MACRO_CONFIG_CONSTANTS ===


def active_movable_sectors() -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    names: List[str] = ["w", "theta_pi"]
    roles: List[str] = ["phi", "psi"]
    if BEHAVIOR_MODE in ("T", "D"):
        names.append("theta_mu")
        roles.append("psi")
    if SOLVER_MODE in ("G2", "TC"):
        names.append("y")
        roles.append("phi")
    if "learned" in (KC_MODE, KA_MODE):
        names.append("eta")
        roles.append("psi")
    return tuple(names), tuple(roles)


def _gauss_hermite_normal_nodes(n_pts: int, device: torch.device) -> Tuple[torch.Tensor, torch.Tensor]:
    """Exact Golub-Welsch standard normal N(0, 1) Gauss-Hermite quadrature nodes & weights in PyTorch FP64 with optional Triton return evaluation."""
    off = torch.sqrt(torch.arange(1, n_pts, dtype=torch.float64))
    J = torch.diag(off, 1) + torch.diag(off, -1)
    vals, vecs = torch.linalg.eigh(J)
    weights = (vecs[0, :] ** 2).contiguous()
    weights = weights / weights.sum()
    return vals.to(device=device).contiguous(), weights.to(device=device).contiguous()


_GH24_Z_CPU, _GH24_W_CPU = _gauss_hermite_normal_nodes(24, torch.device("cpu"))
_GH64_Z_CPU, _GH64_W_CPU = _gauss_hermite_normal_nodes(64, torch.device("cpu"))


def _log_r_gamma(k: float) -> float:
    if k > 1e6:
        return -1.0 / (8.0 * k)
    return -0.5 * math.log(k) + math.lgamma(k + 0.5) - math.lgamma(k)


def gamma_kurtosis_norm_factor(mu_U: float, var_U_gauss: float, excess_var_U: float) -> float:
    if mu_U <= 1e-30 or excess_var_U <= 1e-30 or (not math.isfinite(excess_var_U)):
        return 1.0
    v_g = max(var_U_gauss, 1e-30)
    ex_capped = min(excess_var_U, 4.0 * v_g)
    v_tot = v_g + ex_capped
    k_g = max((mu_U * mu_U) / v_g, 1e-4)
    k_tot = max((mu_U * mu_U) / v_tot, 1e-4)
    fac = math.exp(_log_r_gamma(k_tot) - _log_r_gamma(k_g))
    return min(1.05, max(0.85, fac))


def safe_eigh_torch(A: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
    A_sym = 0.5 * (A + A.transpose(-2, -1))
    if not bool(torch.isfinite(A_sym).all().item()):
        raise FloatingPointError("Non-finite matrix in safe_eigh_torch")
    d = A_sym.shape[-1]
    if A_sym.ndim == 2:
        if not bool(torch.any(A_sym)):
            return (
                torch.zeros(d, dtype=A_sym.dtype, device=A_sym.device),
                torch.eye(d, dtype=A_sym.dtype, device=A_sym.device),
            )
        if A_sym.is_cuda and d <= 640:
            vals_c, vecs_c = torch.linalg.eigh(A_sym.cpu())
            return vals_c.to(device=A_sym.device), vecs_c.to(device=A_sym.device)
        try:
            return torch.linalg.eigh(A_sym)
        except RuntimeError:
            vals_c, vecs_c = torch.linalg.eigh(A_sym.cpu())
            return vals_c.to(device=A_sym.device), vecs_c.to(device=A_sym.device)
    b_cnt = A_sym.shape[0]
    nz_mask = A_sym.abs().amax(dim=(-2, -1)) > 0.0
    vals = torch.zeros((b_cnt, d), dtype=A_sym.dtype, device=A_sym.device)
    vecs = torch.eye(d, dtype=A_sym.dtype, device=A_sym.device).unsqueeze(0).expand(b_cnt, d, d).clone()
    if bool(nz_mask.any().item()):
        sub = A_sym[nz_mask]
        if A_sym.is_cuda and d <= 640:
            v_c, u_c = torch.linalg.eigh(sub.cpu())
            vals[nz_mask] = v_c.to(device=A_sym.device)
            vecs[nz_mask] = u_c.to(device=A_sym.device)
        else:
            try:
                v_d, u_d = torch.linalg.eigh(sub)
                vals[nz_mask] = v_d
                vecs[nz_mask] = u_d
            except RuntimeError:
                v_c, u_c = torch.linalg.eigh(sub.cpu())
                vals[nz_mask] = v_c.to(device=A_sym.device)
                vecs[nz_mask] = u_c.to(device=A_sym.device)
    return vals, vecs


def project_psd_sym_torch(A: torch.Tensor) -> torch.Tensor:
    vals, vecs = safe_eigh_torch(A)
    out = (vecs * torch.clamp(vals, min=0.0).unsqueeze(-2)) @ vecs.transpose(-2, -1)
    if A.ndim == 2 and A.shape[0] == A.shape[1] and (A.shape[0] % S == 0):
        n_sec = A.shape[0] // S
        scale_vec = torch.ones(A.shape[0], dtype=A.dtype, device=A.device)
        for si in range(n_sec):
            r0, r1 = si * S, (si + 1) * S
            tr_raw = float(torch.diagonal(A[r0:r1, r0:r1]).sum().item())
            tr_psd = float(torch.diagonal(out[r0:r1, r0:r1]).sum().item())
            if tr_psd > 1e-30 and tr_psd > max(tr_raw, 0.0):
                scale_vec[r0:r1] = math.sqrt(max(tr_raw, 0.0) / tr_psd)
        out = out * (scale_vec.unsqueeze(1) * scale_vec.unsqueeze(0))
    return 0.5 * (out + out.transpose(-2, -1))


def batch_psd_factor_torch(W: torch.Tensor) -> torch.Tensor:
    """Factor a covariance without perturbing its support, including exact zero blocks."""
    A = 0.5 * (W + W.transpose(-2, -1))
    if not bool(torch.isfinite(A).all()):
        raise FloatingPointError("Non-finite matrix in batch_psd_factor_torch")
    if A.ndim == 3 and len(A) > 1 and torch.equal(A, A[:1].expand_as(A)):
        return batch_psd_factor_torch(A[0]).expand_as(A).clone()
    if not bool(torch.any(A)):
        return torch.zeros_like(A)

    # Exact zero rows and columns are deterministic. Cholesky on their
    # complement is equivalent to factoring a direct sum with an identity,
    # then discarding the entire auxiliary block. No active pivot is shifted.
    inactive = A.abs().amax(dim=-1) == 0
    work = A.clone()
    work.diagonal(dim1=-2, dim2=-1).masked_fill_(inactive, 1.0)
    L, info = torch.linalg.cholesky_ex(work)
    L.masked_fill_(inactive.unsqueeze(-1), 0.0)
    failed = (info != 0) | ~torch.isfinite(L).all(dim=(-2, -1))
    if not bool(failed.any()):
        return L

    # A non-coordinate nullspace needs a spectral factor. The symmetric
    # root keeps the quadrature independent of the signs of eigenvectors.
    vals, vecs = safe_eigh_torch(A if A.ndim == 2 else A[failed])
    F = (vecs * vals.clamp_min(0).sqrt().unsqueeze(-2)) @ vecs.transpose(-2, -1)
    if A.ndim == 2:
        return F.masked_fill_(inactive[:, None], 0.0)
    L[failed] = F.masked_fill_(inactive[failed].unsqueeze(-1), 0.0)
    return L


def build_whitened_antithetic_nodes(Q_total: int, dim: int, device: torch.device, seed: int = 20260501) -> torch.Tensor:
    q_even = max(2, (int(Q_total) // 2) * 2)
    q_half = q_even // 2
    gen = torch.Generator(device="cpu").manual_seed(seed + dim * 97 + q_even)
    if q_even >= 2 * dim:
        z_half = torch.randn((q_half, dim), dtype=torch.float64, generator=gen)
        Z = torch.cat([z_half, -z_half], dim=0)
        cov = (Z.T @ Z) / float(q_even)
        vals, vecs = torch.linalg.eigh(0.5 * (cov + cov.T))
        inv_sqrt = (vecs * (1.0 / torch.sqrt(torch.clamp(vals, min=1e-12))).unsqueeze(0)) @ vecs.T
        Z = Z @ inv_sqrt
    else:
        z_half = torch.zeros((q_half, dim), dtype=torch.float64)
        scale = math.sqrt(float(q_half))
        col_ed = dim
        while col_ed > 0:
            col_st = max(0, col_ed - q_half)
            b_len = col_ed - col_st
            raw_blk = torch.randn((q_half, b_len), dtype=torch.float64, generator=gen)
            q_orth, _ = torch.linalg.qr(raw_blk, mode="reduced")
            z_half[:, col_st:col_ed] = q_orth * scale
            col_ed = col_st
        Z = torch.cat([z_half, -z_half], dim=0)
    return Z.to(device=device)


def build_highdim_feature_table(
    kind: str, role: str, N_dim: int, table_seed: int = 0, device: Optional[torch.device] = None
) -> torch.Tensor:
    assert N_dim > 2 and role in ("phi", "psi") and kind in FEAT_KINDS
    m_bulk = N_dim - 2
    seed_val = (
        FEATURE_MASTER_SEED * 1000003
        + int(table_seed) * 9176
        + (7919 if role == "psi" else 0)
        + int(N_dim) * 31
        + FEAT_KINDS.index(kind) * 131
    ) & 0x7FFFFFFFFFFFFFFF
    gen_q = torch.Generator(device="cpu").manual_seed(seed_val)
    gen_c = torch.Generator(device="cpu").manual_seed((seed_val ^ 0x5DEECE66D) & 0x7FFFFFFFFFFFFFFF)

    if kind == "G":
        values = torch.randn((S, m_bulk), dtype=torch.float64, generator=gen_q)
    elif kind == "K":
        u_exp = torch.rand((S, m_bulk, 4), dtype=torch.float64, generator=gen_q).clamp_(1e-15, 1.0 - 1.0e-15)
        exp4 = (-torch.log(u_exp)).sum(dim=-1)
        values = (exp4 - 4.0) / 2.0
    else:
        half = max(1, m_bulk // 2)
        jitter = (torch.rand((half,), dtype=torch.float64, generator=gen_c) - 0.5) * 0.5
        positive = (torch.arange(half, dtype=torch.float64) + 0.5 + jitter) / float(half)
        centers = torch.cat((-torch.flip(positive, dims=[0]), positive), dim=0)
        if centers.numel() < m_bulk:
            centers = torch.cat((centers, torch.zeros(m_bulk - centers.numel(), dtype=torch.float64)), dim=0)
        centers = centers[:m_bulk]

        w_base = torch.tensor([0.08, 0.16, 0.32] if kind == "H" else [0.04, 0.12, 0.30], dtype=torch.float64)
        reps = (half + 2) // 3
        pos_w = w_base.repeat(reps)[:half]
        all_w = torch.cat((torch.flip(pos_w, dims=[0]), pos_w), dim=0)
        if all_w.numel() < m_bulk:
            all_w = torch.cat((all_w, w_base[: m_bulk - all_w.numel()]), dim=0)
        all_w = all_w[:m_bulk]

        offset = (STATES_CPU.unsqueeze(1) - centers.unsqueeze(0)) / all_w.unsqueeze(0)
        values = torch.clamp(1.0 - offset.abs(), min=0.0) if kind == "H" else torch.tanh(0.5 * offset)
        values = values - values.mean(dim=0, keepdim=True)
        denom = torch.sqrt(torch.clamp((values * values).mean(dim=0, keepdim=True), min=1e-30))
        values = values / denom

    ones = torch.ones((S, 1), dtype=torch.float64)
    table = torch.cat((ones, STATES_CPU.unsqueeze(1), values / math.sqrt(float(m_bulk))), dim=1).contiguous()
    if device is not None:
        return table.to(device=device)
    return table


def build_asymptotic_limiting_gram(kind: str, role: str, device: torch.device) -> torch.Tensor:
    if kind in ("G", "K"):
        x = STATES_CPU
        K_inf = 1.0 + torch.outer(x, x) + torch.eye(S, dtype=torch.float64)
        return K_inf.to(device=device).contiguous()
    Phi_ref = build_highdim_feature_table(kind, role, N_dim=20002, table_seed=0, device=device)
    return (Phi_ref @ Phi_ref.T).contiguous()


def build_env_model(
    env_name: str, gamma: float, delta_m: float, sigma_pi: float, sigma_mu: float, device: torch.device
) -> Dict[str, Any]:
    env_idx = ENV_NAMES.index(env_name)
    if env_idx == 0:
        speed = torch.full((S,), 0.25, dtype=torch.float64)
        direction = torch.ones(S, dtype=torch.float64)
        bias = torch.zeros(S, dtype=torch.float64)
        rewards = torch.zeros(S, dtype=torch.float64)
    elif env_idx == 1:
        speed = torch.full((S,), 0.85, dtype=torch.float64)
        direction = torch.ones(S, dtype=torch.float64)
        bias = 0.28 * torch.sin(2.0 * math.pi * STATES_CPU)
        rewards = torch.exp(-((STATES_CPU.abs() - 0.5) / 0.18) ** 2)
    else:
        xx = STATES_CPU if env_idx == 2 else -STATES_CPU
        z = torch.exp(-((xx - 0.05) / 0.10) ** 2)
        speed = 0.90 - 0.45 * z
        direction = torch.where((xx > -0.10) & (xx < 0.20), -torch.ones_like(xx), torch.ones_like(xx))
        bias = (-0.10 - 0.22 * z) * (1.0 if env_idx == 2 else -1.0)
        rewards = ((xx >= 0.28) & (xx <= 0.50)).to(torch.float64)

    eye = torch.eye(S, dtype=torch.float64)
    P0 = torch.zeros((S, S), dtype=torch.float64)
    P1_raw = torch.zeros((S, S), dtype=torch.float64)
    for g, Pmat in ((0.0, P0), (1.0, P1_raw)):
        if env_idx == 0:
            Pmat.copy_(0.75 * eye + 0.25 * (U_MINUS_CPU.unsqueeze(0) + g * (U_PLUS_CPU - U_MINUS_CPU).unsqueeze(0)))
        else:
            right = speed * (0.1 + 0.8 * g)
            left = speed - right
            left[0] = 0.0
            right[-1] = 0.0
            stay = 1.0 - left - right
            local = torch.diag(stay) + torch.diag(right[:-1], diagonal=1) + torch.diag(left[1:], diagonal=-1)
            Pmat.copy_((1.0 - RESET) * local + (RESET / float(S)))
    P_diff = P1_raw - P0

    gate_mu0 = torch.special.ndtr((direction * delta_m + bias) / math.sqrt(1.0 + sigma_mu * sigma_mu))
    gate_pi0 = torch.special.ndtr(bias / math.sqrt(1.0 + sigma_pi * sigma_pi))
    gate_b0 = (0.75 * gate_pi0 + 0.25 * gate_mu0) if BEHAVIOR_MODE == "B" else gate_mu0
    P_mu = P0 + gate_b0.unsqueeze(1) * P_diff
    uniform = torch.full((S,), 1.0 / float(S), dtype=torch.float64)
    q = torch.linalg.solve(eye - P_mu.T + torch.ones((S, S), dtype=torch.float64) / float(S), uniform)
    q = torch.clamp(q, min=1e-15)
    q = q / q.sum()
    q_cdf = torch.cumsum(q, dim=0)
    q_cdf[-1] = 1.0

    P_pi0 = P0 + gate_pi0.unsqueeze(1) * P_diff
    start_vec = uniform if OBJECTIVE_MODE == "J" else q
    d_pi0 = torch.linalg.solve(eye - gamma * P_pi0.T, (1.0 - gamma) * start_vec)
    interest = ((1.0 - gamma) * uniform / q) if OBJECTIVE_MODE == "J" else torch.full((S,), 1.0 - gamma, dtype=torch.float64)
    exact_mult0 = d_pi0 / q
    fixed_mult = 1.0 + 0.5 * STATES_CPU

    has_zero_atom = env_idx in (2, 3)
    has_low_reward_phase = env_idx in (1, 2, 3)
    if has_zero_atom:
        zero_mask = (rewards == 0.0).to(torch.float64)
    elif env_idx == 1:
        zero_mask = (rewards <= 0.02).to(torch.float64)
    else:
        zero_mask = torch.zeros(S, dtype=torch.float64)
    M_Z = P_mu * zero_mask.unsqueeze(0)
    q_zero_iid = float(torch.sum((q.unsqueeze(1) * P_mu) * zero_mask.unsqueeze(0)).item()) if has_low_reward_phase else 0.0

    return {
        "env_idx": env_idx,
        "env_name": env_name,
        "reset": RESET,
        "gamma": float(gamma),
        "delta_m": float(delta_m),
        "sigma_pi": float(sigma_pi),
        "sigma_mu": float(sigma_mu),
        "has_zero_atom": has_zero_atom,
        "has_low_reward_phase": has_low_reward_phase,
        "q_zero_iid": q_zero_iid,
        "states": STATES_CPU.to(device),
        "u_plus": U_PLUS_CPU.to(device),
        "u_minus": U_MINUS_CPU.to(device),
        "speed": speed.to(device),
        "direction": direction.to(device),
        "bias": bias.to(device),
        "rewards": rewards.to(device),
        "zero_mask": zero_mask.to(device),
        "P0": P0.to(device),
        "P_diff": P_diff.to(device),
        "P_mu": P_mu.to(device),
        "M_Z": M_Z.to(device),
        "q": q.to(device),
        "q_cdf": q_cdf.to(device),
        "interest": interest.to(device),
        "exact_mult": exact_mult0.to(device),
        "fixed_mult": fixed_mult.to(device),
        "gh_z": _GH24_Z_CPU.to(device),
        "gh_w": _GH24_W_CPU.to(device),
        "gh64_z": _GH64_Z_CPU.to(device),
        "gh64_w": _GH64_W_CPU.to(device),
        "mask_r": torch.tensor([[1.0] * (S - 1) + [0.0]], dtype=torch.float64, device=device),
        "mask_l": torch.tensor([[0.0] + [1.0] * (S - 1)], dtype=torch.float64, device=device),
    }


@torch.no_grad()
def batched_behavior_laws_gpu(
    env_gpu: Dict[str, Any],
    M_pi: torch.Tensor,
    M_mu: Optional[torch.Tensor],
    gamma: float,
    sigma_pi: float,
    sigma_mu: float,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    if BEHAVIOR_MODE == "A":
        return env_gpu["q"], env_gpu["q_cdf"], env_gpu["interest"]

    squeeze = M_pi.ndim == 1
    if squeeze:
        M_pi = M_pi.unsqueeze(0)
    R_cnt = M_pi.shape[0]
    device = M_pi.device
    env_idx = int(env_gpu["env_idx"])
    reset_p = float(env_gpu["reset"])
    inv_den_pi = 1.0 / math.sqrt(1.0 + sigma_pi * sigma_pi)
    inv_den_mu = 1.0 / math.sqrt(1.0 + sigma_mu * sigma_mu)

    if M_mu is None:
        mmu_mat = torch.full_like(M_pi, float(env_gpu["delta_m"]))
    elif M_mu.ndim == 1:
        mmu_mat = M_mu.unsqueeze(0).expand(R_cnt, S)
    else:
        mmu_mat = M_mu

    if env_idx == 0:
        gate_t = torch.special.ndtr(M_pi * inv_den_pi)
        nu_gate = torch.special.ndtr(mmu_mat * inv_den_mu)
        gate_b = (0.75 * gate_t + 0.25 * nu_gate) if BEHAVIOR_MODE == "B" else nu_gate
        u_minus = env_gpu["u_minus"]
        du = env_gpu["u_plus"] - u_minus
        inner_base = torch.matmul(gate_b, u_minus)
        inner_delta = torch.matmul(gate_b, du)
        factor = inner_base / torch.clamp(1.0 - inner_delta, min=1e-15)
        q_dyn = u_minus.unsqueeze(0) + factor.unsqueeze(1) * du.unsqueeze(0)
    else:
        dir_t = env_gpu["direction"].unsqueeze(0)
        bias_t = env_gpu["bias"].unsqueeze(0)
        speed_t = env_gpu["speed"].unsqueeze(0)
        gate_t = torch.special.ndtr((dir_t * M_pi + bias_t) * inv_den_pi)
        nu_gate = torch.special.ndtr((dir_t * mmu_mat + bias_t) * inv_den_mu)
        gate_b = (0.75 * gate_t + 0.25 * nu_gate) if BEHAVIOR_MODE == "B" else nu_gate

        right = speed_t * (0.1 + 0.8 * gate_b) * env_gpu["mask_r"]
        left = (speed_t - speed_t * (0.1 + 0.8 * gate_b)) * env_gpu["mask_l"]
        stay = 1.0 - left - right

        z = 1.0 - reset_p
        z_col = torch.zeros((R_cnt, 1), dtype=torch.float64, device=device)
        lower = torch.cat([z_col, -z * right[:, :-1]], dim=1)
        upper = torch.cat([-z * left[:, 1:], z_col], dim=1)
        diag = 1.0 - z * stay
        rhs = torch.full((R_cnt, S), reset_p / float(S), dtype=torch.float64, device=device)

        for shift in (1, 2, 4, 8, 16, 32, 64):
            fac_l = lower[:, shift:] / diag[:, :-shift]
            d_sub_l = fac_l * upper[:, :-shift]
            r_sub_l = fac_l * rhs[:, :-shift]
            a_new_part = -fac_l * lower[:, :-shift]

            fac_u = upper[:, :-shift] / diag[:, shift:]
            d_sub_u = fac_u * lower[:, shift:]
            r_sub_u = fac_u * rhs[:, shift:]
            c_new_part = -fac_u * upper[:, shift:]

            zeros_pad = torch.zeros((R_cnt, shift), dtype=torch.float64, device=device)
            diag = diag - torch.cat([zeros_pad, d_sub_l], dim=1) - torch.cat([d_sub_u, zeros_pad], dim=1)
            rhs = rhs - torch.cat([zeros_pad, r_sub_l], dim=1) - torch.cat([r_sub_u, zeros_pad], dim=1)
            lower = torch.cat([zeros_pad, a_new_part], dim=1)
            upper = torch.cat([c_new_part, zeros_pad], dim=1)

        q_dyn = rhs / diag

    q_dyn = torch.clamp(q_dyn, min=1e-15)
    q_dyn = q_dyn / q_dyn.sum(dim=1, keepdim=True)
    q_cdf_dyn = torch.cumsum(q_dyn, dim=1)
    q_cdf_dyn[:, -1] = 1.0
    if OBJECTIVE_MODE == "J":
        interest_dyn = (1.0 - gamma) / (float(S) * q_dyn)
    else:
        interest_dyn = torch.full_like(q_dyn, 1.0 - gamma)

    if squeeze:
        return q_dyn.squeeze(0), q_cdf_dyn.squeeze(0), interest_dyn.squeeze(0)
    return q_dyn, q_cdf_dyn, interest_dyn


def sample_iid_states_gpu(q_cdf: torch.Tensor, u_s: torch.Tensor) -> torch.Tensor:
    if q_cdf.ndim == 1:
        return torch.searchsorted(q_cdf, u_s, right=True).clamp_(0, S - 1)
    return torch.searchsorted(q_cdf.contiguous(), u_s.unsqueeze(1).contiguous(), right=True).squeeze(1).clamp_(0, S - 1)


def gather_state_vec_gpu(vec: torch.Tensor, s_idx: torch.Tensor) -> torch.Tensor:
    if vec.ndim == 1:
        return vec[s_idx]
    return vec.gather(1, s_idx.unsqueeze(1)).squeeze(1)


@torch.no_grad()
def batched_exact_occupancy_gpu(
    env_gpu: Dict[str, Any],
    M_pi: torch.Tensor,
    gamma: float,
    sigma_pi: float,
    M_mu: Optional[torch.Tensor] = None,
    q_override: Optional[torch.Tensor] = None,
) -> torch.Tensor:
    squeeze = M_pi.ndim == 1
    if squeeze:
        M_pi = M_pi.unsqueeze(0)
    R_cnt = M_pi.shape[0]
    device = M_pi.device
    env_idx = int(env_gpu["env_idx"])
    reset_p = float(env_gpu["reset"])
    inv_den = 1.0 / math.sqrt(1.0 + sigma_pi * sigma_pi)

    if q_override is not None:
        q_mat = q_override.unsqueeze(0).expand(R_cnt, S) if q_override.ndim == 1 else q_override
    elif BEHAVIOR_MODE != "A":
        q_dyn, _, _ = batched_behavior_laws_gpu(
            env_gpu, M_pi, M_mu, gamma, sigma_pi, float(env_gpu["sigma_mu"])
        )
        q_mat = q_dyn.unsqueeze(0).expand(R_cnt, S) if q_dyn.ndim == 1 else q_dyn
    else:
        q_mat = env_gpu["q"].unsqueeze(0).expand(R_cnt, S)

    if OBJECTIVE_MODE == "J":
        start_mat = torch.full((R_cnt, S), 1.0 / float(S), dtype=torch.float64, device=device)
    else:
        start_mat = q_mat

    if env_idx == 0:
        gate = torch.special.ndtr(M_pi * inv_den)
        denom = 1.0 - 0.75 * gamma
        u_minus = env_gpu["u_minus"]
        du = env_gpu["u_plus"] - u_minus
        base = ((1.0 - gamma) * start_mat + 0.25 * gamma * u_minus.unsqueeze(0)) / denom
        alpha = 0.25 * gamma / denom
        inner_base = torch.sum(gate * base, dim=1)
        inner_delta = torch.matmul(gate, du)
        factor = alpha * inner_base / torch.clamp(1.0 - alpha * inner_delta, min=1e-15)
        d_pi = base + factor.unsqueeze(1) * du.unsqueeze(0)
    else:
        dir_t = env_gpu["direction"].unsqueeze(0)
        bias_t = env_gpu["bias"].unsqueeze(0)
        speed_t = env_gpu["speed"].unsqueeze(0)
        gate = torch.special.ndtr((dir_t * M_pi + bias_t) * inv_den)
        right = speed_t * (0.1 + 0.8 * gate) * env_gpu["mask_r"]
        left = (speed_t - speed_t * (0.1 + 0.8 * gate)) * env_gpu["mask_l"]
        stay = 1.0 - left - right

        z = gamma * (1.0 - reset_p)
        rhs = (1.0 - gamma) * start_mat + (gamma * reset_p / float(S))
        z_col = torch.zeros((R_cnt, 1), dtype=torch.float64, device=device)
        lower = torch.cat([z_col, -z * right[:, :-1]], dim=1)
        upper = torch.cat([-z * left[:, 1:], z_col], dim=1)
        diag = 1.0 - z * stay

        for shift in (1, 2, 4, 8, 16, 32, 64):
            fac_l = lower[:, shift:] / diag[:, :-shift]
            d_sub_l = fac_l * upper[:, :-shift]
            r_sub_l = fac_l * rhs[:, :-shift]
            a_new_part = -fac_l * lower[:, :-shift]

            fac_u = upper[:, :-shift] / diag[:, shift:]
            d_sub_u = fac_u * lower[:, shift:]
            r_sub_u = fac_u * rhs[:, shift:]
            c_new_part = -fac_u * upper[:, shift:]

            zeros_pad = torch.zeros((R_cnt, shift), dtype=torch.float64, device=device)
            diag = diag - torch.cat([zeros_pad, d_sub_l], dim=1) - torch.cat([d_sub_u, zeros_pad], dim=1)
            rhs = rhs - torch.cat([zeros_pad, r_sub_l], dim=1) - torch.cat([r_sub_u, zeros_pad], dim=1)
            lower = torch.cat([zeros_pad, a_new_part], dim=1)
            upper = torch.cat([c_new_part, zeros_pad], dim=1)

        d_pi = rhs / diag

    f_star = d_pi / q_mat
    return f_star.squeeze(0) if squeeze else f_star


def _mellin_lambda(p: float, gamma: float, delta_m: float, sigma_pi: float, sigma_mu: float) -> float:
    dp = sigma_pi**2 + p * (sigma_mu**2 - sigma_pi**2)
    if dp <= 0.0:
        return float("inf")
    return (
        p * math.log(gamma)
        + (p * math.log(sigma_mu / sigma_pi) - 0.5 * math.log(dp / (sigma_pi ** 2)))
        + (p * (p - 1.0) * (delta_m ** 2)) / (2.0 * dp)
    )


def _trace_kesten_root(
    gamma: float, delta_m: float, sigma_pi: float, sigma_mu: float,
    p_pole: Optional[float],
) -> Optional[float]:
    """Positive root above one of log E[(gamma rho)^p], when it exists."""
    if not 0.0 < gamma < 1.0:
        return None
    if sigma_pi == sigma_mu:
        if delta_m == 0.0:
            return None
        return 1.0 - 2.0 * sigma_pi**2 * math.log(gamma) / delta_m**2
    lo = 1.0
    if p_pole is not None:
        # The moment diverges at this endpoint. It is not a candidate root.
        hi = p_pole
    else:
        log_max = (math.log(gamma) + math.log(sigma_mu / sigma_pi)
                   + delta_m**2 / (2.0 * (sigma_mu**2 - sigma_pi**2)))
        if log_max <= 0.0:
            return None
        hi = 2.0
        while _mellin_lambda(hi, gamma, delta_m, sigma_pi, sigma_mu) < 0.0:
            lo, hi = hi, 2.0 * hi
    for _ in range(64):
        mid = (lo + hi) / 2.0
        if _mellin_lambda(mid, gamma, delta_m, sigma_pi, sigma_mu) > 0.0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def compute_theoretical_c2_and_tmax(
    gamma: float, delta_m: float, sigma_pi: float, sigma_mu: float, R_traj: int
) -> Dict[str, Any]:
    d2 = 2.0 * (sigma_mu ** 2) - (sigma_pi ** 2)
    p_pole: Optional[float] = None
    if sigma_pi > sigma_mu:
        p_pole = (sigma_pi ** 2) / ((sigma_pi ** 2) - (sigma_mu ** 2))

    has_trace = "trace" in (KC_MODE, KA_MODE)
    if BEHAVIOR_MODE == "B":
        return {
            "D_2": d2,
            "v_crit": float("inf"),
            "pareto_p_pole": None,
            "innate_gauss_pole": False,
            "M2_mellin": gamma ** 2,
            "kesten_kappa": None,
            "cramer_rate_Iv2": 0.0,
            "c2_satisfied_at_origin": True,
            "theoretical_T_max": None,
        }

    kappa = _trace_kesten_root(gamma, delta_m, sigma_pi, sigma_mu, p_pole) if has_trace else None
    if d2 <= 0.0:
        return {
            "D_2": d2,
            "v_crit": 0.5 * d2,
            "pareto_p_pole": p_pole,
            "innate_gauss_pole": True,
            "M2_mellin": float("inf"),
            "kesten_kappa": kappa,
            "cramer_rate_Iv2": float("inf"),
            "c2_satisfied_at_origin": False,
            "theoretical_T_max": 0.0,
        }

    v_crit = 0.5 * d2
    lam2 = _mellin_lambda(2.0, gamma, delta_m, sigma_pi, sigma_mu)
    try:
        m2 = math.exp(lam2)
    except OverflowError:
        m2 = float("inf")
    iv2 = (
        0.5 * math.log(d2 / (sigma_pi ** 2))
        - ((sigma_mu ** 2) - (sigma_pi ** 2)) / d2
        + (2.0 * (sigma_mu ** 2) * (delta_m ** 2)) / (d2 ** 2)
    )
    c2_ok = (not has_trace) or m2 < 1.0
    t_max = None if c2_ok else math.log(float(max(R_traj, 2))) / max(iv2, 1e-15)
    return {
        "D_2": d2,
        "v_crit": v_crit,
        "pareto_p_pole": p_pole,
        "innate_gauss_pole": False,
        "M2_mellin": m2,
        "kesten_kappa": kappa,
        "cramer_rate_Iv2": iv2,
        "c2_satisfied_at_origin": c2_ok,
        "theoretical_T_max": t_max,
    }


def _normal_edge_marks(
    env: Dict[str, Any], mean: torch.Tensor, variance: float,
    target: torch.Tensor, sig_pi2: float, *,
    log_mass: Optional[torch.Tensor] = None, reward_power: int = 0,
    second: bool = True,
) -> Tuple[torch.Tensor, ...]:
    """Transition integrals with target score powers 0,1,2.

    A tilted normal carries the mass of pi^2/mu. For pi itself (no
    log_mass), return derivatives in the target mean, so the last mark
    is score^2 - 1/sig_pi^2. E1's Gaussian reward can be absorbed before
    integration. The other environments reward the destination.
    """
    if reward_power:
        # exp[-k(a-s)^2/2] N(a;m,v) = exp(log_z) N(a;m',v').
        den = 1.0 + reward_power * variance
        state = env["states"]
        log_z = -0.5 * (math.log(den) + (reward_power / den) * (mean - state).square())
        mean = (mean + reward_power * variance * state) / den
        variance /= den
    else:
        log_z = 0.0
    # E[Phi(d*A+b)] = Phi(z) for A normal and d=+/-1. The centered
    # first and second score marks follow by differentiating Phi(z).
    den_gate = math.sqrt(1.0 + variance)
    direction = env["direction"]
    z = (direction * mean + env["bias"]) / den_gate
    gate = torch.special.ndtr(z)
    corr = direction * (variance / (sig_pi2 * den_gate))
    pdf = torch.exp(-0.5 * z.square()) / math.sqrt(2.0 * math.pi)
    diff = env["P_diff"]
    edge = torch.addcmul(env["P0"], gate.unsqueeze(2), diff)
    if log_mass is None and reward_power == 0:
        # Unweighted target transition. The mean score is exactly zero.
        first = (corr * pdf).unsqueeze(2) * diff
        if not second:
            return edge, first
        return edge, first, (-z * corr).unsqueeze(2) * first

    mass = torch.exp(log_z if log_mass is None else log_mass + log_z)
    edge.mul_(mass.unsqueeze(2))
    score = (mean - target) / sig_pi2
    gate_term = (mass * corr * pdf).unsqueeze(2) * diff
    first = torch.addcmul(gate_term, score.unsqueeze(2), edge)
    if not second:
        return edge, first
    square = score.square() + (variance - (sig_pi2 if log_mass is None else 0.0)) / sig_pi2**2
    last = torch.addcmul(square.unsqueeze(2) * edge, (2 * score - z * corr).unsqueeze(2), gate_term)
    return edge, first, last


@torch.no_grad()
def eval_conditional_edge_kernels_runtime(
    env_gpu: Dict[str, Any],
    gamma: float,
    sigma_pi: float,
    sigma_mu: float,
    eta_w: float,
    eta_pi: float,
    eta_y: float,
    eta_f: float,
    batch_B: int,
    V_w: torch.Tensor,
    M_pi: torch.Tensor,
    M_mu: torch.Tensor,
    Y_field: Optional[torch.Tensor] = None,
    F_learned: Optional[torch.Tensor] = None,
    need_p2: bool = True,
    compute_dtype: Optional[torch.dtype] = None,
    single_edge: bool = False,
) -> Dict[str, Any]:
    """
    Analytic action integrals for the Gaussian policies. The bounded mixture
    uses Gauss-Hermite quadrature for its non-Gaussian second-moment density.
    """
    K_cnt = V_w.shape[0]
    device = V_w.device
    env_idx = int(env_gpu["env_idx"])
    sig_pi2 = sigma_pi * sigma_pi
    sig_mu2 = sigma_mu * sigma_mu
    d2_val = 2.0 * sig_mu2 - sig_pi2
    has_learned = F_learned is not None
    has_y = Y_field is not None
    has_exact = "exact" in (KC_MODE, KA_MODE)

    q_nodes, _, interest_nodes = batched_behavior_laws_gpu(
        env_gpu, M_pi, M_mu, gamma, sigma_pi, sigma_mu
    )
    f_exact_f64 = (
        batched_exact_occupancy_gpu(env_gpu, M_pi, gamma, sigma_pi, M_mu=M_mu, q_override=q_nodes)
        if has_exact
        else None
    )
    _ = compute_dtype
    dt = torch.float64

    V_w_d = V_w.to(dt)
    M_pi_d = M_pi.to(dt)
    M_mu_d = M_mu.to(dt)
    Y_d = Y_field.to(dt) if has_y and Y_field is not None else None
    F_l_d = F_learned.to(dt) if has_learned and F_learned is not None else None
    f_ex_d = f_exact_f64.to(dt) if has_exact and f_exact_f64 is not None else None

    P0 = env_gpu["P0"].to(dt)
    P_diff = env_gpu["P_diff"].to(dt)
    P_mu = env_gpu["P_mu"].to(dt)
    rewards = env_gpu["rewards"].to(dt)
    interest_mat = interest_nodes.unsqueeze(0).to(dt) if interest_nodes.ndim == 1 else interest_nodes.to(dt)
    k0_fix = env_gpu["fixed_mult"].to(dt)

    if single_edge:
        # Rows of x are ordered by (initial state, node). Keep all successors
        # for V and the learned field, but only the visited policy at the source.
        def all_states(field):
            return field.reshape(S, -1, S).transpose(0, 1)
        def source(field):
            return all_states(field).diagonal(dim1=1, dim2=2)
        V_next = all_states(V_w_d)
        V_w_d, M_pi_d, M_mu_d = source(V_w_d), source(M_pi_d), source(M_mu_d)
        K_cnt = V_w_d.shape[0]
        if f_ex_d is not None:
            f_ex_d = source(f_ex_d)
        if F_l_d is not None:
            d_if_next = all_states(interest_mat - F_l_d)
            F_l_d = source(F_l_d)
    else:
        V_next = V_w_d.unsqueeze(1)

    def _mult_tbl(mtype: str) -> torch.Tensor:
        if mtype in ("unit", "trace"):
            return torch.ones((K_cnt, S), dtype=dt, device=device)
        if mtype == "fixed":
            return k0_fix.unsqueeze(0).expand(K_cnt, S)
        if mtype == "exact" and f_ex_d is not None:
            return f_ex_d
        if mtype == "learned" and F_l_d is not None:
            return F_l_d
        return torch.ones((K_cnt, S), dtype=dt, device=device)

    kc_s = _mult_tbl(KC_MODE)
    ka_s = _mult_tbl(KA_MODE)

    P_pi, dP_pi = _normal_edge_marks(env_gpu, M_pi_d, sig_pi2, M_pi_d, sig_pi2, second=False)

    if BEHAVIOR_MODE == "A":
        P_mu_nodes = P_mu.unsqueeze(0)
    else:
        inv_den_mu = 1.0 / math.sqrt(1.0 + sig_mu2)
        if env_idx == 0:
            nu_g0 = torch.special.ndtr(M_mu_d * inv_den_mu)
        else:
            nu_g0 = torch.special.ndtr((env_gpu["direction"].unsqueeze(0) * M_mu_d + env_gpu["bias"].unsqueeze(0)) * inv_den_mu)
        P_mu_nodes = P0.unsqueeze(0) + nu_g0.unsqueeze(2) * P_diff.unsqueeze(0)
        if BEHAVIOR_MODE == "B":
            P_mu_nodes = 0.75 * P_pi + 0.25 * P_mu_nodes

    if env_idx == 0:
        R_pi, dR_pi = _normal_edge_marks(
            env_gpu, M_pi_d, sig_pi2, M_pi_d, sig_pi2, reward_power=1, second=False,
        )
    else:
        rew_v = rewards.view(1, 1, S)
        R_pi = P_pi * rew_v
        dR_pi = dP_pi * rew_v

    U_td = gamma * V_next - V_w_d.unsqueeze(2)
    B_f = float(batch_B)
    sw = (eta_w / B_f) * kc_s
    sa = (eta_pi / B_f) * ka_s

    M1_delta = R_pi + U_td * P_pi
    M1_actor = dR_pi + U_td * dP_pi

    if SOLVER_MODE == "TD" or Y_d is None:
        g_w_s = sw.unsqueeze(2) * M1_delta
        g_w_sp = None
        g_y = None
    elif SOLVER_MODE == "G2":
        g_w_s = (sw * Y_d).unsqueeze(2) * P_pi
        g_w_sp = -gamma * g_w_s
        g_y = (eta_y / B_f) * (kc_s.unsqueeze(2) * M1_delta - Y_d.unsqueeze(2) * P_mu_nodes)
    else:  # TC
        g_w_s = sw.unsqueeze(2) * M1_delta
        g_w_sp = -gamma * (sw * Y_d).unsqueeze(2) * P_pi
        g_y = (eta_y / B_f) * (kc_s.unsqueeze(2) * M1_delta - Y_d.unsqueeze(2) * P_mu_nodes)

    g_a = sa.unsqueeze(2) * M1_actor
    if has_learned and F_l_d is not None:
        d_if_v = d_if_next if single_edge else (interest_mat - F_l_d).unsqueeze(1)
        g_e = (eta_f / B_f) * (P_mu_nodes * d_if_v + gamma * F_l_d.unsqueeze(2) * P_pi)
    else:
        g_e = None

    out: Dict[str, Any] = {
        "g_w": g_w_s,
        "g_w_sp": g_w_sp,
        "g_a": g_a,
        "g_y": g_y,
        "g_e": g_e,
        "P_pi": P_pi,
        "P_mu_nodes": P_mu_nodes,
        "q_nodes": q_nodes,
        "f_exact": f_exact_f64,
    }
    if single_edge:
        out["gate_mu"] = nu_g0
    if not need_p2:
        return out

    if BEHAVIOR_MODE == "B":
        eps_mix = 0.25
        z = env_gpu["gh_z"].to(dt).view(1, -1, 1)
        w = env_gpu["gh_w"].to(dt).view(1, -1, 1)
        a1 = M_pi_d.unsqueeze(1) + sigma_pi * z
        sc1 = z / sigma_pi
        gate1 = torch.special.ndtr(env_gpu["direction"] * a1 + env_gpu["bias"])
        p_pi1 = (1.0 / sigma_pi) * torch.exp(-0.5 * z * z)
        p_mu1 = (1.0 / sigma_mu) * torch.exp(-0.5 * ((a1 - M_mu_d.unsqueeze(1)) / sigma_mu) ** 2)
        rho1 = p_pi1 / torch.clamp((1.0 - eps_mix) * p_pi1 + eps_mix * p_mu1, min=1e-30)
        w2 = w * rho1

        def _marks(power: int) -> Tuple[torch.Tensor, ...]:
            factor = w2 if power == 0 else w2 * torch.exp(-0.5 * power * (a1 - env_gpu["states"]).square())
            def edge(mark: torch.Tensor) -> torch.Tensor:
                c0 = mark.sum(1)
                cg = (mark * gate1).sum(1)
                return c0.unsqueeze(2) * P0 + cg.unsqueeze(2) * P_diff
            return edge(factor), edge(factor * sc1), edge(factor * sc1.square())
    else:
        pref_p2 = (sig_mu2) / (sigma_pi * math.sqrt(d2_val))
        m2 = (2.0 * sig_mu2 * M_pi_d - sig_pi2 * M_mu_d) / d2_val
        var2 = sig_pi2 * sig_mu2 / d2_val
        log_lam = math.log(pref_p2) + (M_pi_d - M_mu_d).square() / d2_val

        def _marks(power: int) -> Tuple[torch.Tensor, ...]:
            return _normal_edge_marks(
                env_gpu, m2, var2, M_pi_d, sig_pi2, log_mass=log_lam, reward_power=power,
            )

    Z2_0, Z2_1, Z2_2 = _marks(0)

    if env_idx == 0:
        R2_0, R2_1, R2_2 = _marks(1)
        RR2_0, RR2_1, RR2_2 = _marks(2)
    else:
        rew_v = rewards.view(1, 1, S)
        rew2_v = (rewards * rewards).view(1, 1, S)
        R2_0, R2_1, R2_2 = Z2_0 * rew_v, Z2_1 * rew_v, Z2_2 * rew_v
        RR2_0, RR2_1, RR2_2 = Z2_0 * rew2_v, Z2_1 * rew2_v, Z2_2 * rew2_v

    U_sq = U_td * U_td
    D2_0 = RR2_0 + 2.0 * U_td * R2_0 + U_sq * Z2_0
    D2_1 = RR2_1 + 2.0 * U_td * R2_1 + U_sq * Z2_1
    D2_2 = RR2_2 + 2.0 * U_td * R2_2 + U_sq * Z2_2

    if SOLVER_MODE == "G2" and Y_d is not None:
        q_ww = ((sw * Y_d) ** 2).unsqueeze(2) * Z2_0
        q_wa = (sw * Y_d * sa).unsqueeze(2) * (R2_1 + U_td * Z2_1)
    else:
        q_ww = (sw * sw).unsqueeze(2) * D2_0
        q_wa = (sw * sa).unsqueeze(2) * D2_1
    q_aa = (sa * sa).unsqueeze(2) * D2_2

    if has_y and Y_d is not None:
        sy = eta_y / B_f
        q_yy = (sy * sy) * ((kc_s * kc_s).unsqueeze(2) * D2_0 - 2.0 * (kc_s * Y_d).unsqueeze(2) * M1_delta + (Y_d * Y_d).unsqueeze(2) * P_mu_nodes)
        q_wy = (sw * sy).unsqueeze(2) * (kc_s.unsqueeze(2) * D2_0 - Y_d.unsqueeze(2) * M1_delta)
        q_ay = (sa * sy).unsqueeze(2) * (kc_s.unsqueeze(2) * D2_1 - Y_d.unsqueeze(2) * M1_actor)
    else:
        q_yy = q_wy = q_ay = None

    if has_learned and F_l_d is not None:
        sf = eta_f / B_f
        fs_v = F_l_d.unsqueeze(2)
        q_ee = (sf * sf) * (
            P_mu_nodes * (d_if_v * d_if_v)
            + 2.0 * gamma * fs_v * d_if_v * P_pi
            + (gamma * gamma) * (fs_v * fs_v) * Z2_0
        )
        M2_delta = R2_0 + U_td * Z2_0
        M2_actor = R2_1 + U_td * Z2_1
        q_we = (sw.unsqueeze(2) * sf) * (d_if_v * M1_delta + gamma * fs_v * M2_delta)
        q_ae = (sa.unsqueeze(2) * sf) * (d_if_v * M1_actor + gamma * fs_v * M2_actor)
    else:
        q_ee = q_we = q_ae = None

    out.update(
        q_ww=q_ww, q_wa=q_wa, q_aa=q_aa,
        q_yy=q_yy, q_wy=q_wy, q_ay=q_ay,
        q_ee=q_ee, q_we=q_we, q_ae=q_ae,
        Z2_0=Z2_0,
    )
    return out


@torch.no_grad()
def single_step_excess_radial_var_runtime(
    env_gpu: Dict[str, Any],
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    eta_w: float,
    eta_pi: float,
    batch_B: int,
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    p_state: torch.Tensor,
    v_bar: torch.Tensor,
    m_bar: torch.Tensor,
    m_mu_bar: torch.Tensor,
    f_bar: Optional[torch.Tensor] = None,
    active_edge_only: bool = False,
) -> Tuple[float, float]:
    if BEHAVIOR_MODE in ("B", "D"):
        return 0.0, 0.0
    device = K_phi.device
    sig_pi2 = sigma_pi * sigma_pi
    sig_mu2 = sigma_mu * sigma_mu
    if 4.0 * sig_mu2 - 3.0 * sig_pi2 <= 0.25 * sig_pi2:
        return 0.0, 0.0
    z = env_gpu["gh64_z"].view(-1, 1)
    w = env_gpu["gh64_w"].view(-1, 1)
    a = m_mu_bar.unsqueeze(0) + sigma_mu * z

    u_pi = a - m_bar.unsqueeze(0)
    rho = (sigma_mu / sigma_pi) * torch.exp(0.5 * z * z - 0.5 * (u_pi * u_pi) / sig_pi2)
    f_ex = (
        batched_exact_occupancy_gpu(
            env_gpu, m_bar, gamma, sigma_pi, M_mu=m_mu_bar if BEHAVIOR_MODE in ("T", "D") else None
        )
        if "exact" in (KC_MODE, KA_MODE) else None
    )

    def _mult_vec(mtype: str) -> torch.Tensor:
        if mtype == "fixed":
            return env_gpu["fixed_mult"]
        if mtype == "exact" and f_ex is not None:
            return f_ex
        if mtype == "learned" and f_bar is not None:
            return f_bar
        return torch.ones(S, dtype=torch.float64, device=device)

    kc_s = eta_w * _mult_vec(KC_MODE)
    ka_s = eta_pi * _mult_vec(KA_MODE) / sig_pi2

    env_idx = int(env_gpu["env_idx"])
    if env_idx == 0:
        gate = torch.special.ndtr(a).expand(64, S)
    else:
        gate = torch.special.ndtr(env_gpu["direction"].unsqueeze(0) * a + env_gpu["bias"].unsqueeze(0))

    P_a = env_gpu["P0"].unsqueeze(0) + gate.unsqueeze(2) * env_gpu["P_diff"].unsqueeze(0)
    if active_edge_only:
        act_mask = (1.0 - env_gpu["zero_mask"]).view(1, 1, S)
        P_a = P_a * act_mask

    W_joint = w.unsqueeze(2) * p_state.view(1, S, 1) * P_a
    mass_tot = float(W_joint.sum().item())
    if mass_tot <= 1e-24:
        return 0.0, 0.0
    W_joint = W_joint / mass_tot

    U_td = (gamma * v_bar.unsqueeze(0) - v_bar.unsqueeze(1)).unsqueeze(0)
    if env_idx == 0:
        r_gs = torch.exp(-0.5 * (a - env_gpu["states"].unsqueeze(0)) ** 2).unsqueeze(2)
        delta = r_gs + U_td
    else:
        delta = env_gpu["rewards"].view(1, 1, S) + U_td

    alpha_w = kc_s.view(1, S, 1) * rho.unsqueeze(2) * delta
    alpha_a = ka_s.view(1, S, 1) * (rho * u_pi).unsqueeze(2) * delta

    def _sector_excess(alpha: torch.Tensor, K_mat: torch.Tensor) -> float:
        b1 = torch.sum(W_joint * alpha, dim=(0, 2))
        q1_diag = torch.sum(W_joint * (alpha * alpha), dim=(0, 2))
        K_Sig = K_mat * q1_diag.unsqueeze(0) - torch.outer(K_mat @ b1, b1)
        tr_Sy2 = float(torch.sum(K_Sig * K_Sig.T).item())

        Kb1 = K_mat @ b1
        b1_Kb1 = float(torch.dot(b1, Kb1).item())
        K_diag = torch.diag(K_mat).view(1, S, 1)
        Kb1_v = Kb1.view(1, S, 1)

        tilde_norm2 = (alpha * alpha) * K_diag - 2.0 * alpha * Kb1_v + b1_Kb1
        mu_dot_tilde = alpha * Kb1_v - b1_Kb1

        e_tn2 = float(torch.sum(W_joint * tilde_norm2).item())
        e_tn4 = float(torch.sum(W_joint * (tilde_norm2 * tilde_norm2)).item())
        var_tn2 = max(0.0, e_tn4 - e_tn2 * e_tn2)
        cum3 = float(torch.sum(W_joint * mu_dot_tilde * tilde_norm2).item())

        B_f = float(batch_B)
        dv = (var_tn2 - 2.0 * tr_Sy2) / (B_f ** 3) + (4.0 * cum3) / (B_f ** 2)
        return max(0.0, dv) * mass_tot

    return _sector_excess(alpha_w, K_phi), _sector_excess(alpha_a, K_psi)


@torch.no_grad()
def exact_first_step_single_jump_norms_runtime(
    env_gpu: Dict[str, Any],
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    eta_w: float,
    eta_pi: float,
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    p_init: torch.Tensor,
) -> Tuple[float, float]:
    device = K_phi.device
    sig_pi2 = sigma_pi * sigma_pi
    z = env_gpu["gh64_z"].view(-1, 1)
    w = env_gpu["gh64_w"].view(-1, 1)

    if BEHAVIOR_MODE == "B":
        eps_mix = 0.25
        a_pi = sigma_pi * z
        p_pi_a = (1.0 / sigma_pi) * torch.exp(-0.5 * z * z)
        p_mu_a = (1.0 / sigma_mu) * torch.exp(-0.5 * ((a_pi - delta_m) / sigma_mu) ** 2)
        a = a_pi
        # Under a ~ pi, weight in E_mu[|rho * ...|] is 1 since rho >= 0 and mu * rho = pi!
        rho_eff = torch.ones_like(a)
        _ = (eps_mix, p_pi_a, p_mu_a)
    else:
        a = delta_m + sigma_mu * z
        rho_eff = (sigma_mu / sigma_pi) * torch.exp(0.5 * z * z - 0.5 * (a * a) / sig_pi2)

    f_ex0 = batched_exact_occupancy_gpu(env_gpu, torch.zeros(S, dtype=torch.float64, device=device), gamma, sigma_pi)

    def _mult0(mtype: str) -> torch.Tensor:
        if mtype == "fixed":
            return env_gpu["fixed_mult"]
        if mtype == "exact":
            return f_ex0
        return torch.ones(S, dtype=torch.float64, device=device)

    kc0 = _mult0(KC_MODE) if SOLVER_MODE != "G2" else torch.zeros(S, dtype=torch.float64, device=device)
    ka0 = _mult0(KA_MODE)
    phi_norm = torch.sqrt(torch.clamp(torch.diag(K_phi), min=0.0))
    psi_norm = torch.sqrt(torch.clamp(torch.diag(K_psi), min=0.0))

    env_idx = int(env_gpu["env_idx"])
    if env_idx == 0:
        r_abs = torch.exp(-0.5 * (a - env_gpu["states"].unsqueeze(0)) ** 2)
        ew_s = torch.sum(w * rho_eff * r_abs, dim=0)
        ea_s = torch.sum(w * rho_eff * r_abs * (torch.abs(a) / sig_pi2), dim=0)
    else:
        gate = torch.special.ndtr(env_gpu["direction"].unsqueeze(0) * a + env_gpu["bias"].unsqueeze(0))
        P_a = env_gpu["P0"].unsqueeze(0) + gate.unsqueeze(2) * env_gpu["P_diff"].unsqueeze(0)
        e_r_abs = torch.matmul(P_a, torch.abs(env_gpu["rewards"]))
        ew_s = torch.sum(w * rho_eff * e_r_abs, dim=0)
        ea_s = torch.sum(w * rho_eff * e_r_abs * (torch.abs(a) / sig_pi2), dim=0)

    w_norm_1 = float(torch.sum(p_init * eta_w * torch.abs(kc0) * phi_norm * ew_s).item())
    th_norm_1 = float(torch.sum(p_init * eta_pi * torch.abs(ka0) * psi_norm * ea_s).item())
    return w_norm_1, th_norm_1


def _gap_covariance(W: torch.Tensor) -> torch.Tensor:
    """Coefficient covariance of m_pi - m_mu, retaining both cross blocks for T and D."""
    a = slice(S, 2 * S)
    if BEHAVIOR_MODE not in ("T", "D"):
        return W[..., a, a]
    b = slice(2 * S, 3 * S)
    return W[..., a, a] + W[..., b, b] - W[..., a, b] - W[..., b, a]


def _track_old_beta(x: torch.Tensor, rate: float, offset: int, eta_pi: float) -> torch.Tensor:
    """Apply the T/D map to the last axis before adding any batch innovation."""
    out = x.clone()
    if BEHAVIOR_MODE == "D":
        pull = eta_pi * 0.05
        out[..., S : 2 * S] = (1.0 - pull) * x[..., S : 2 * S] + pull * x[..., offset : offset + S]
    out[..., offset : offset + S] = (1.0 - rate) * x[..., offset : offset + S] + rate * x[..., S : 2 * S]
    return out


def _tracked_td_rollout(
    env: Dict[str, Any], K_phi: torch.Tensor, K_psi: torch.Tensor,
    p0: torch.Tensor, mean: torch.Tensor, cov: torch.Tensor,
    alpha_mu: float, alpha_pi_e0: float, gamma: float, delta_m: float,
    sigma_pi: float, sigma_mu: float, eta_w: float, eta_pi: float,
    eta_y: float, eta_f: float, batch_B: int, deterministic: bool,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Integrate a frozen TD segment, then reset the next start independently."""
    # At a reset, all start states share one Gaussian law. Use the same full-rank
    # quadrature for the prefix visits, q_mu in the multipliers and the carried
    # parameters. This includes their cross moments without freezing q_mu.
    if deterministic:
        x = mean[None]
    else:
        vals, vecs = safe_eigh_torch(cov)
        root = (vecs * vals.clamp_min(0).sqrt()) @ vecs.T
        x = mean + env["_rollout_nodes"] @ root
    learned = x.shape[1] == 4 * S
    edge = eval_conditional_edge_kernels_runtime(
        env, gamma, sigma_pi, sigma_mu, eta_w, eta_pi, eta_y, eta_f, batch_B,
        x[:, :S] @ K_phi, alpha_pi_e0 + x[:, S:2*S] @ K_psi,
        alpha_mu * delta_m + x[:, 2*S:3*S] @ K_psi, None,
        1.0 + x[:, 3*S:] @ K_psi if learned else None,
        need_p2=True, compute_dtype=torch.float64,
    )
    P = edge["P_mu_nodes"]
    gw, ga = edge["g_w"], edge["g_a"]
    # F_k[u,i] = E[1{s_k=u} sum_{j<k} A_j[i] | x]. Its sum over k
    # contracts with the next edge once for every ordered pair j < k.
    p = p0.expand(len(x), S)
    visits = torch.zeros_like(p)
    F = x.new_zeros((len(x), S, x.shape[1]))
    prefix = torch.zeros_like(F)
    idx = torch.arange(S, device=x.device)
    for _ in range(batch_B):
        visits += p
        prefix += F
        F = torch.bmm(P.transpose(1, 2), F)
        F[:, :, :S] += (p.unsqueeze(2) * gw).transpose(1, 2)
        F[:, :, S:2*S] += (p.unsqueeze(2) * ga).transpose(1, 2)
        if learned:
            F[:, idx, 3*S + idx] += torch.bmm(p.unsqueeze(1), edge["g_e"]).squeeze(1)
        p = torch.bmm(p.unsqueeze(1), P).squeeze(1)

    carry = _track_old_beta(x, env["_eta_mu_track"], 2*S, eta_pi)
    jump = F.sum(dim=1)
    cross = carry.T @ jump
    cross[:, :S] += (prefix * gw.sum(2).unsqueeze(2)).sum(0).T
    cross[:, S:2*S] += (prefix * ga.sum(2).unsqueeze(2)).sum(0).T
    if learned:
        cross[:, 3*S:] += prefix.flatten(0, 1).T @ edge["g_e"].flatten(0, 1)
    second = carry.T @ carry + cross + cross.T
    # Same-edge products: critic and actor act at the source, eta at the destination.
    def same(key: str) -> torch.Tensor:
        return (visits * edge[key].sum(2)).sum(0)

    second[idx, idx] += same("q_ww")
    wa = same("q_wa")
    second[idx, S + idx] += wa
    second[S + idx, idx] += wa
    second[S + idx, S + idx] += same("q_aa")
    if learned:
        second[3*S + idx, 3*S + idx] += (visits.unsqueeze(2) * edge["q_ee"]).sum((0, 1))
        for start, key in ((0, "q_we"), (S, "q_ae")):
            pair = (visits.unsqueeze(2) * edge[key]).sum(0)
            second[start:start+S, 3*S:] += pair
            second[3*S:, start:start+S] += pair.T
    first = (carry + jump).mean(0)
    second = second / len(x)
    if not (torch.isfinite(first).all() and torch.isfinite(second).all()):
        raise FloatingPointError("Non-finite tracked rollout moments")
    return p0, p0[:, None] * first, p0[:, None, None] * second


# BEGIN_TRACKED_MARKOV_HELPERS
def _markov_psd_check(solver, apply):
    """Check endpoint covariances before the next Gaussian integration."""
    components = [(1, solver.p1_vec, solver.mu1_mat, solver.W1_ten)]
    if solver.use_two_phase:
        components.append((0, solver.p0_vec, solver.mu0_mat, solver.W0_ten))
    info = solver.markov_psd_audit
    changes = []
    for phase, mass, _, cov in components:
        # Test up to eigensolver roundoff, without adding jitter to the moments.
        scale = cov.abs().amax((1, 2))
        eps = torch.finfo(cov.dtype).eps
        tol = 64 * eps * solver.D * scale.clamp_min(torch.finfo(cov.dtype).tiny / eps)
        eye = torch.eye(solver.D, device=cov.device, dtype=cov.dtype)
        failed = torch.linalg.cholesky_ex(cov + tol[:, None, None] * eye)[1] > 0
        where = torch.nonzero(failed & (mass > 0), as_tuple=True)[0]
        if not len(where):
            continue
        vals, vecs = safe_eigh_torch(cov[where])
        bad = vals[:, 0] < -tol[where]
        if not bool(bad.any()):
            continue
        where, vals, vecs = where[bad], vals[bad], vecs[bad]
        delta = (vecs * (-vals.clamp_max(0))[:, None, :]) @ vecs.transpose(1, 2)
        changes.append((phase, mass, cov, where, delta, vals[:, 0]))
    if not changes:
        return True

    root = torch.block_diag(*[
        solver.K_phi_sqrt if role == "phi" else solver.K_psi_sqrt for role in solver.sec_roles
    ])
    def relative(change, raw):
        numerator = torch.linalg.matrix_norm(root @ change @ root)
        denominator = torch.linalg.matrix_norm(root @ raw @ root)
        ratio = 100 * numerator / denominator.clamp_min(torch.finfo(raw.dtype).tiny)
        if not bool(torch.isfinite(ratio).all()):
            raise FloatingPointError("Non-finite Markov covariance correction")
        return ratio

    raw = torch.zeros_like(root)
    total = torch.zeros_like(root)
    for _, mass, mean, cov in components:
        centered = mean - solver.cbar
        raw += torch.einsum("s,sij->ij", mass, cov) + centered.T @ (mass[:, None] * centered)
    worst = None
    for phase, mass, cov, where, delta, minima in changes:
        total += torch.einsum("s,sij->ij", mass[where], delta)
        ratios = relative(delta, cov[where])
        i = int(ratios.argmax())
        event = {
            "n": solver.step_num, "t": solver.step_num * solver.B, "phase": phase,
            "state_index": int(where[i]), "mass": float(mass[where[i]]),
            "relative_pct": float(ratios[i]), "raw_min_eigenvalue": float(minima[i]),
        }
        if worst is None or event["relative_pct"] > worst["relative_pct"]:
            worst = event
        if apply:
            cov[where] += delta
    ratio = float(relative(total, raw))
    key = "applied" if apply else "before_refinement"
    stats = info[key]
    stats["batches"] += 1
    stats["component_count"] += sum(len(c[3]) for c in changes)
    stats["raw_min_eigenvalue"] = min(stats["raw_min_eigenvalue"], min(float(c[5].min()) for c in changes))
    if stats["worst_component"] is None or worst["relative_pct"] > stats["worst_component"]["relative_pct"]:
        stats["worst_component"] = worst
    if stats["worst_total"] is None or ratio > stats["worst_total"]["relative_pct"]:
        stats["worst_total"] = {"n": solver.step_num, "t": solver.step_num * solver.B, "relative_pct": ratio}
    return False


def _advance_tracked_markov(solver):
    """Retry the same old-state update with extra quadrature before a PSD repair."""
    before = vars(solver).copy()
    before["env"] = dict(solver.env)
    if solver.use_two_phase and 0 < float(solver.p0_vec.sum()) < 1e-4:
        # Only the negligible phase merge zeros tensors in place.
        for key in ("p0_vec", "mu0_mat", "W0_ten"):
            before[key] = before[key].clone()
    if not solver.step():
        return False
    if _markov_psd_check(solver, apply=False):
        return True

    vars(solver).update(before)
    if solver.B == 1:
        old_nodes = solver.env["_single_edge_nodes"]
        solver.env["_single_edge_nodes"] = build_whitened_antithetic_nodes(
            2 * len(old_nodes), solver.D, solver.device, seed=solver.env["_bridge_seed"],
        )
    else:
        solver.env["_bridge_blocks"] = 4
    ok = solver.step()
    if solver.B == 1:
        solver.env["_single_edge_nodes"] = old_nodes
    else:
        solver.env.pop("_bridge_blocks")
    if not ok:
        return False
    if not _markov_psd_check(solver, apply=True):
        solver.cbar, solver.Vc = solver.total_moments()
        solver._update_vs_diagnostics()
    return True


def _tracked_markov_response(
    env, K_phi, K_psi, p, mean, cov, nodes, edge, alpha_mu, alpha_pi_e0,
    gamma, delta_m, sigma_pi, sigma_mu, eta_w, eta_pi, eta_f, batch_B,
    low_only, transition, w_node,
):
    """Stein cross moments for the frozen TD/D Markov path, indexed by endpoint.

    If Y=L(X-m), Stein gives E[Y f(X)] = LW E[grad f]. Apply it to
    endpoint probability and to each new marked edge. For earlier marked
    edges, transport their accumulated cross moment through the next gate.
    All products below use the same Gaussian node within a path.
    """
    _, Q, D = nodes.shape
    learned = D == 4 * S
    idx = torch.arange(S, device=p.device)
    rate = float(env.get("_eta_mu_track", 0.10))
    x = nodes.reshape(S * Q, D)
    y = _track_old_beta((nodes - mean[:, None]).reshape(S * Q, D), rate, 2 * S, eta_pi)
    lw = _track_old_beta(cov.transpose(1, 2), rate, 2 * S, eta_pi).transpose(1, 2)
    lw = lw * (p / Q)[:, None, None]

    def response(start, gram):
        return (lw[:, :, start:start+S] @ gram).repeat_interleave(Q, dim=0)

    uw = response(0, K_phi)
    up = response(S, K_psi)
    um = response(2 * S, K_psi)
    uf = response(3 * S, K_psi) if learned else None
    v = x[:, :S] @ K_phi
    mp = alpha_pi_e0 + x[:, S:2*S] @ K_psi
    mm = alpha_mu * delta_m + x[:, 2*S:3*S] @ K_psi
    fv = (1.0 + x[:, 3*S:] @ K_psi) if learned else None
    pp, dp, ddp = _normal_edge_marks(env, mp, sigma_pi**2, mp, sigma_pi**2)
    if env["env_idx"] == 0:
        r, dr, ddr = _normal_edge_marks(env, mp, sigma_pi**2, mp, sigma_pi**2, reward_power=1)
    else:
        r, dr, ddr = (env["rewards"] * a for a in (pp, dp, ddp))
    td = gamma * v[:, None, :] - v[:, :, None]
    delta, score, dscore = r + td * pp, dr + td * dp, ddr + td * ddp
    q = edge["q_nodes"]
    exact = edge["f_exact"]
    den = math.sqrt(1.0 + sigma_mu**2)
    z = (env["direction"] * mm + env["bias"]) / den
    nu = torch.special.ndtr(z)
    dnu = torch.exp(-0.5 * z.square()) * env["direction"] / (math.sqrt(2.0 * math.pi) * den)
    dp_mu = dnu[:, :, None] * env["P_diff"]
    if learned or exact is not None:
        # Differentiate q_mu and d_pi at each old node, before averaging.
        eye = torch.eye(S, dtype=x.dtype, device=x.device)
        jq = torch.linalg.solve(
            eye - edge["P_mu_nodes"].transpose(1, 2) + 1.0 / S,
            dp_mu.transpose(1, 2) * q[:, None, :],
        )
        uq = torch.bmm(um, jq.transpose(1, 2)) / q[:, None, :]
    if learned:
        interest = (1.0 - gamma) / (S * q)
        ui = -uq * interest[:, None, :]
    if exact is not None:
        jd = torch.linalg.solve(
            eye - gamma * pp.transpose(1, 2), gamma * dp.transpose(1, 2) * (exact * q)[:, None, :]
        )
        ue = torch.bmm(up, jd.transpose(1, 2)) / q[:, None, :] - uq * exact[:, None, :]

    def multiplier(mode):
        if mode == "fixed":
            return env["fixed_mult"][None, :, None], None
        if mode == "exact":
            return exact[:, :, None], ue
        if mode == "learned":
            return fv[:, :, None], uf
        return 1.0, None

    kc, uc = multiplier(KC_MODE)
    ka, ua = multiplier(KA_MODE)
    sw = (eta_w / batch_B) * kc
    sa = (eta_pi / batch_B) * ka
    sf = eta_f / batch_B
    mask = env["zero_mask"] if low_only else 1.0
    diff = env["P_diff"] * mask
    nu0 = w_node @ nu / p.sum()
    pref = env["P0"] * mask + nu0[:, None] * diff
    dpm = dp_mu * mask
    # u_prefix[:, :, v] is LW grad P(s_k=v|X), with old component weights.
    u_prefix = torch.zeros_like(um)
    carry_force = x.new_zeros(S, D, D)

    def transport(P, a):
        return (P.T @ a.reshape(S, D * D)).reshape(S, D, D)

    def source(u, a):
        return torch.bmm(u.permute(2, 1, 0), a.permute(1, 0, 2)).permute(2, 1, 0)

    def target(u, a):
        return torch.bmm(u.permute(2, 1, 0), a.permute(2, 0, 1))

    def advance(k, prob, prefix, gw, ga, ge):
        nonlocal carry_force, u_prefix
        # For a previous mark A, split A*P = A*Pref + Abar*(P-Pref)
        # + (A-Abar)*(P-Pref). The first term uses the accumulated moment,
        # the second Stein, the last the same-node centered product.
        if k:
            avg = prefix.reshape(S, Q, S, D).mean(1).repeat_interleave(Q, dim=0)
            residual = (prefix - avg) * (nu - nu0)[:, :, None]
            extra = torch.bmm(y.T.expand(S, -1, -1), (w_node[:, None, None] * residual).permute(1, 0, 2))
            extra += torch.bmm(um.permute(2, 1, 0), (dnu[:, :, None] * avg).permute(1, 0, 2))
            carry_force = transport(pref, carry_force) + transport(diff, extra)
        f = prob[:, :, None]
        if not (low_only and env["has_zero_atom"]):
            for start, g, weight, deriv, mark, dmark, uk, lr in (
                (0, gw, sw, pp, delta, score, uc, eta_w),
                (S, ga, sa, dp, score, dscore, ua, eta_pi),
            ):
                block = carry_force[:, :, start:start+S]
                block += source(u_prefix, g)
                vmark = f * weight * deriv * mask
                block -= source(uw, vmark)
                block += target(uw, gamma * vmark)
                block += source(up, f * weight * dmark * mask)
                if uk is not None:
                    block += source(uk, (lr / batch_B) * f * mark * mask)
        if learned:
            add = torch.bmm(u_prefix, ge)
            add += torch.bmm(uf, sf * gamma * f * pp * mask)
            add += torch.bmm(up, sf * gamma * f * fv[:, :, None] * dp * mask)
            add += torch.bmm(um, sf * f * (interest - fv)[:, None, :] * dpm)
            add += (ui - uf) * sf * (f * transition).sum(1)[:, None, :]
            carry_force[idx, :, 3*S + idx] += add.sum(0).T
        u_prefix = torch.bmm(u_prefix, transition) + torch.bmm(um, f * dpm)

    def finish(first, second, mean_carried):
        u = u_prefix.reshape(S, Q, D, S).sum(1)
        first += u.sum(0).T
        cross = (mean_carried.T @ u.reshape(S, D * S)).reshape(D, D, S).permute(2, 0, 1)
        second += cross + cross.transpose(1, 2)
        # E[(YY^T-LWL^T)F] = E[(LW grad F)Y^T] for endpoint mass F.
        centered = torch.bmm(u_prefix.permute(2, 1, 0), y.expand(S, -1, -1))
        second += 0.5 * (centered + centered.transpose(1, 2))
        return carry_force

    return advance, finish


def _tracked_single_edge(
    env, K_phi, K_psi, p, mean, cov, alpha_mu, alpha_pi_e0, gamma, delta_m,
    sigma_pi, sigma_mu, eta_w, eta_pi, eta_f, zero_only, cache,
):
    """Integrate the joint carried state and single transition with positive weights.

    The start fixes the only visited row, so all D Gaussian directions can be
    integrated at each start without building Q×S×S×S transition tensors.
    """
    D = mean.shape[1]
    learned = D == 4 * S
    idx = torch.arange(S, device=mean.device)

    def integrate(x, wt):
        Q = x.shape[1]
        flat = x.reshape(S*Q, D)
        edge = eval_conditional_edge_kernels_runtime(
            env, gamma, sigma_pi, sigma_mu, eta_w, eta_pi, 0.0, eta_f, 1,
            flat[:, :S] @ K_phi, alpha_pi_e0 + flat[:, S:2*S] @ K_psi,
            alpha_mu*delta_m + flat[:, 2*S:3*S] @ K_psi, None,
            1 + flat[:, 3*S:] @ K_psi if learned else None, single_edge=True,
        )
        y = _track_old_beta(x, env["_eta_mu_track"], 2*S, eta_pi)
        del flat, x
        # P(s,v|x) = P0(s,v) + gate(s,x) Pdiff(s,v).
        # Transport the full carried second moment with two S×D×D matrices.
        transition = edge["P_mu_nodes"].transpose(0, 1) * wt
        mass = transition.sum((0, 1))
        first = transition.reshape(-1, S).T @ y.reshape(-1, D)
        def weighted_old_second(gate):
            return torch.bmm(y.transpose(1, 2), gate * y).reshape(S, D*D)
        second = env["P0"].T @ weighted_old_second(wt)
        second += env["P_diff"].T @ weighted_old_second(wt * edge["gate_mu"].T[:, :, None])
        second = second.reshape(S, D, D)
        # Add only the active source and successor coordinates per transition.
        def weighted(name):
            return edge[name].transpose(0, 1) * wt
        def jump_moment(name):
            return weighted(name).sum(1).T
        for start, key in ((0, "g_w"), (S, "g_a")):
            mark = weighted(key)
            first[:, start:start+S] += mark.sum(1).T
            cross = torch.bmm(y.transpose(1, 2), mark).permute(2, 1, 0)
            second[:, :, start:start+S] += cross
            second[:, start:start+S, :] += cross.transpose(1, 2)
        second[:, idx, idx] += jump_moment("q_ww")
        wa = jump_moment("q_wa")
        second[:, idx, S+idx] += wa
        second[:, S+idx, idx] += wa
        second[:, S+idx, S+idx] += jump_moment("q_aa")
        if learned:
            ge = weighted("g_e")
            first[idx, 3*S+idx] += ge.sum((0, 1))
            cross = ge.reshape(-1, S).T @ y.reshape(-1, D)
            second[idx, 3*S+idx, :] += cross
            second[idx, :, 3*S+idx] += cross
            second[idx, 3*S+idx, 3*S+idx] += weighted("q_ee").sum((0, 1))
            for start, key in ((0, "q_we"), (S, "q_ae")):
                pair = jump_moment(key)
                second[idx, start:start+S, 3*S+idx] += pair
                second[idx, 3*S+idx, start:start+S] += pair
        return mass, first, second

    if cache:
        result = cache[0]
    else:
        weight = p[:, None, None]
        if not bool(torch.any(cov)):
            result = integrate(mean[:, None, :], weight)
        else:
            root = batch_psd_factor_torch(cov)
            nodes = env["_single_edge_nodes"]
            weight = weight / len(nodes)
            result = None
            for z in nodes.split(256):
                partial = integrate(mean[:, None, :] + z @ root.transpose(1, 2), weight)
                if result is None:
                    result = partial
                else:
                    for total, term in zip(result, partial):
                        total.add_(term)
                del partial
        mass, first, second = result
        result = mass, first, 0.5 * (second + second.transpose(1, 2))
        if cache is not None:
            cache.append(result)
    if not zero_only:
        return result
    # For B=1 the low-reward event is determined entirely by the endpoint.
    return tuple(t * env["zero_mask"].reshape((S,) + (1,) * (t.ndim-1)) for t in result)


# END_TRACKED_MARKOV_HELPERS


@torch.no_grad()
def propagate_markov_bridge_runtime(
    *,
    env_gpu: Dict[str, Any],
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    P_pows: torch.Tensor,
    MZ_pows: torch.Tensor,
    Z_state: torch.Tensor,
    p_in: torch.Tensor,
    mu_in: torch.Tensor,
    W_in: torch.Tensor,
    alpha_mu: float,
    alpha_pi_e0: float,
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    eta_w: float,
    eta_pi: float,
    eta_y: float,
    eta_f: float,
    batch_B: int,
    zero_reward_only: bool = False,
    deterministic_c0: bool = False,
    cached_pair: Optional[List[Any]] = None,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """
    Propagate Gaussian moments by state and terminal endpoint. For tracked TD/D,
    integrate B=1 on full-rank nodes and B>1 using finite outer quadrature and
    a Stein response for the carried state and each marked edge.
    """
    device = K_phi.device
    sec_names, _ = active_movable_sectors()
    D = len(sec_names) * S
    off_map = {nm: i * S for i, nm in enumerate(sec_names)}
    has_beta = "theta_mu" in off_map
    has_y = "y" in off_map
    has_eta = "eta" in off_map
    has_exact = "exact" in (KC_MODE, KA_MODE)
    exact_zero_phase0 = bool(env_gpu["has_zero_atom"])
    dyn_beh = BEHAVIOR_MODE != "A"

    if env_gpu.get("_bridge_blocks", 1) > 1:
        # Extra quadrature uses sequential blocks, not a larger device allocation.
        result = None
        count = env_gpu["_bridge_blocks"]
        for i in range(count):
            chunk = dict(env_gpu, _bridge_blocks=1, _bridge_seed=env_gpu["_bridge_seed"] + i * 1000003)
            partial = propagate_markov_bridge_runtime(
                env_gpu=chunk, K_phi=K_phi, K_psi=K_psi, P_pows=P_pows, MZ_pows=MZ_pows,
                Z_state=Z_state, p_in=p_in, mu_in=mu_in, W_in=W_in,
                alpha_mu=alpha_mu, alpha_pi_e0=alpha_pi_e0, gamma=gamma, delta_m=delta_m,
                sigma_pi=sigma_pi, sigma_mu=sigma_mu, eta_w=eta_w, eta_pi=eta_pi, eta_y=eta_y,
                eta_f=eta_f, batch_B=batch_B, zero_reward_only=zero_reward_only,
                deterministic_c0=deterministic_c0,
            )
            if result is None:
                result = partial
            else:
                for total, term in zip(result, partial):
                    total.add_(term)
        return tuple(t / count for t in result)
    if "_single_edge_nodes" in env_gpu:
        return _tracked_single_edge(
            env_gpu, K_phi, K_psi, p_in, mu_in, W_in, alpha_mu, alpha_pi_e0,
            gamma, delta_m, sigma_pi, sigma_mu, eta_w, eta_pi, eta_f,
            zero_reward_only, cached_pair,
        )
    if "_rollout_nodes" in env_gpu and not zero_reward_only:
        return _tracked_td_rollout(
            env_gpu, K_phi, K_psi, p_in, mu_in[0], W_in[0],
            alpha_mu, alpha_pi_e0, gamma, delta_m, sigma_pi, sigma_mu,
            eta_w, eta_pi, eta_y, eta_f, batch_B, deterministic_c0,
        )

    P_step = env_gpu["M_Z"] if zero_reward_only else env_gpu["P_mu"]
    P_pw = MZ_pows if zero_reward_only else P_pows

    if (not dyn_beh) and zero_reward_only and exact_zero_phase0 and (not has_eta) and (not has_y) and (not has_beta):
        return (
            p_in @ P_pw[batch_B],
            torch.zeros((S, D), dtype=torch.float64, device=device),
            torch.zeros((S, D, D), dtype=torch.float64, device=device),
        )

    tracked_markov = (SAMPLING_MODE == "M" and BEHAVIOR_MODE == "D" and
                      OBJECTIVE_MODE == "J" and SOLVER_MODE == "TD")
    w_max = float(W_in.abs().max().item()) if not deterministic_c0 else 0.0
    is_det = deterministic_c0 or w_max == 0.0

    if cached_pair is not None and len(cached_pair) > 0:
        cache_obj = cached_pair[0]
        C_nodes = cache_obj["C_nodes"]
        ek_bar = cache_obj["ek_bar"]
        jac_data = cache_obj["jac_data"]
        ek_raw = cache_obj["ek_raw"]
        Q_s = cache_obj["Q_s"]
    else:
        if is_det:
            Q_s = 1
            C_nodes = mu_in.unsqueeze(1)
        else:
            if Z_state.ndim == 3:
                Z_s = Z_state
                Q_s = Z_s.shape[1]
            else:
                Q_s = MARKOV_NODES_PER_STATE
                q_half = Q_s // 2
                # A perturbation of the moments must not alter the integration
                # rule at a fixed step. Both phases use the same paired nodes.
                seed = int(env_gpu.get("_bridge_seed", 20260707))
                step = int(env_gpu.get("_bridge_step", 0))
                gen_z = torch.Generator(device="cpu").manual_seed(seed + int(batch_B) * 131 + step)
                z_h = torch.randn((S, q_half, D), dtype=torch.float64, generator=gen_z).to(device)
                z_h = z_h / torch.sqrt(torch.clamp((z_h * z_h).mean(dim=1, keepdim=True), min=1e-12))
                Z_s = torch.cat([z_h, -z_h], dim=1)
            L_raw = batch_psd_factor_torch(W_in)
            _, sec_roles_loc = active_movable_sectors()
            L_in = L_raw.clone()
            eye_sec = torch.eye(S, dtype=torch.float64, device=device).unsqueeze(0)
            for _si, _sr in enumerate(sec_roles_loc):
                _r0, _r1 = _si * S, (_si + 1) * S
                _Kg = K_phi if _sr == "phi" else K_psi
                _tr_raw = torch.sum(torch.matmul(W_in[:, _r0:_r1, _r0:_r1], _Kg) * eye_sec, dim=(1, 2)).clamp_min(0.0)
                _Ls = L_raw[:, _r0:_r1, :]
                _tr_psd = torch.sum(_Ls * torch.matmul(_Kg, _Ls), dim=(1, 2))
                _rat = torch.where(
                    _tr_psd > 1e-30,
                    torch.sqrt(torch.clamp(_tr_raw / torch.clamp(_tr_psd, min=1e-30), min=0.0, max=1.0)),
                    torch.ones_like(_tr_psd),
                )
                L_in[:, _r0:_r1, :] = _Ls * _rat.view(-1, 1, 1)
            C_nodes = mu_in.unsqueeze(1) + torch.bmm(Z_s, L_in.transpose(1, 2))

        K_tot = S * Q_s
        C_flat = C_nodes.reshape(K_tot, D)
        V_w = C_flat[:, :S] @ K_phi
        M_pi = alpha_pi_e0 + (C_flat[:, S : 2 * S] @ K_psi)
        if has_beta:
            o_m = off_map["theta_mu"]
            M_mu = alpha_mu * delta_m + (C_flat[:, o_m : o_m + S] @ K_psi)
        else:
            M_mu = torch.full_like(M_pi, alpha_mu * delta_m)
        Y_f = (C_flat[:, off_map["y"] : off_map["y"] + S] @ K_phi) if has_y else None
        F_l = (1.0 + C_flat[:, off_map["eta"] : off_map["eta"] + S] @ K_psi) if has_eta else None

        ek_raw = eval_conditional_edge_kernels_runtime(
            env_gpu, gamma, sigma_pi, sigma_mu, eta_w, eta_pi, eta_y, eta_f, batch_B,
            V_w, M_pi, M_mu, Y_f, F_l, need_p2=True, compute_dtype=torch.float64,
        )

        def _avg_q(t_opt: Optional[torch.Tensor]) -> Optional[torch.Tensor]:
            if t_opt is None:
                return None
            return t_opt.to(torch.float64).reshape(S, Q_s, S, S).mean(dim=1)

        ek_bar = {
            k: _avg_q(v) if (isinstance(v, torch.Tensor) and v.ndim == 3 and k != "P_mu_nodes") else v
            for k, v in ek_raw.items()
        }

        jac_data: Dict[str, Any] = {}
        if not is_det and not tracked_markov:
            env_idx = int(env_gpu["env_idx"])
            j_dt = torch.float64
            M_pi_j = M_pi.to(j_dt)
            M_mu_j = M_mu.to(j_dt)
            V_w_j = V_w.to(j_dt)
            P_diff_j = env_gpu["P_diff"].to(j_dt)
            rewards_j = env_gpu["rewards"].to(j_dt)
            k0_fix_j = env_gpu["fixed_mult"].to(j_dt)
            B_f = float(batch_B)

            f_ex_q = ek_raw["f_exact"].to(j_dt) if (has_exact and ek_raw["f_exact"] is not None) else None
            F_l_j = F_l.to(j_dt) if F_l is not None else None
            Y_f_j = Y_f.to(j_dt) if Y_f is not None else None

            def _m_q(mtype: str) -> torch.Tensor:
                if mtype == "fixed":
                    return k0_fix_j.unsqueeze(0).expand(K_tot, S)
                if mtype == "exact" and f_ex_q is not None:
                    return f_ex_q
                if mtype == "learned" and F_l_j is not None:
                    return F_l_j
                return torch.ones((K_tot, S), dtype=j_dt, device=device)

            kc_q = _m_q(KC_MODE)
            ka_q = _m_q(KA_MODE)
            sw_q = (eta_w / B_f) * kc_q
            sa_q = (eta_pi / B_f) * ka_q

            P_pi_q, dP_pi_q, ddP_pi_q = _normal_edge_marks(
                env_gpu, M_pi_j, sigma_pi**2, M_pi_j, sigma_pi**2,
            )

            if env_idx == 0:
                R_pi_q, dR_pi_q, ddR_pi_q = _normal_edge_marks(
                    env_gpu, M_pi_j, sigma_pi**2, M_pi_j, sigma_pi**2, reward_power=1,
                )
            else:
                rew_v = rewards_j.view(1, 1, S)
                R_pi_q = P_pi_q * rew_v
                dR_pi_q = dP_pi_q * rew_v
                ddR_pi_q = ddP_pi_q * rew_v

            U_td_q = gamma * V_w_j.unsqueeze(1) - V_w_j.unsqueeze(2)
            M1_del_q = R_pi_q + U_td_q * P_pi_q
            M1_act_q = dR_pi_q + U_td_q * dP_pi_q
            dM1_act_q = ddR_pi_q + U_td_q * ddP_pi_q

            def _avg3(x: torch.Tensor) -> torch.Tensor:
                return x.reshape(S, Q_s, S, S).mean(dim=1)

            def _avg2(x: torch.Tensor) -> torch.Tensor:
                return x.reshape(S, Q_s, S).mean(dim=1)

            P_pi_b = _avg3(P_pi_q)
            P_mu_b = (
                _avg3(ek_raw["P_mu_nodes"].to(j_dt))
                if dyn_beh
                else env_gpu["P_mu"].to(j_dt).unsqueeze(0).expand(S, S, S)
            )
            jac_data["j_dt"] = j_dt
            jac_data["P_pi_b"] = P_pi_b
            jac_data["dP_pi_b"] = _avg3(dP_pi_q)
            jac_data["P_mu_b"] = P_mu_b
            jac_data["sw_P_pi"] = _avg3(sw_q.unsqueeze(2) * P_pi_q)
            jac_data["sw_M1_act"] = _avg3(sw_q.unsqueeze(2) * M1_act_q)
            jac_data["M1_del_b"] = _avg3(M1_del_q)
            jac_data["sa_dP_pi"] = _avg3(sa_q.unsqueeze(2) * dP_pi_q)
            jac_data["sa_dM1_act"] = _avg3(sa_q.unsqueeze(2) * dM1_act_q)
            jac_data["M1_act_b"] = _avg3(M1_act_q)

            if has_beta and BEHAVIOR_MODE in ("T", "D"):
                inv_den_mu = 1.0 / math.sqrt(1.0 + sigma_mu * sigma_mu)
                if env_idx == 0:
                    z_m = M_mu_j * inv_den_mu
                    dnu_dm = (inv_den_mu / math.sqrt(2.0 * math.pi)) * torch.exp(-0.5 * z_m * z_m)
                else:
                    z_m = (env_gpu["direction"].unsqueeze(0) * M_mu_j + env_gpu["bias"].unsqueeze(0)) * inv_den_mu
                    dnu_dm = env_gpu["direction"].unsqueeze(0) * (inv_den_mu / math.sqrt(2.0 * math.pi)) * torch.exp(-0.5 * z_m * z_m)
                dP_mu_beta_q = dnu_dm.unsqueeze(2) * P_diff_j.unsqueeze(0)
                jac_data["dP_mu_beta_b"] = _avg3(dP_mu_beta_q)

            if has_y and Y_f_j is not None:
                jac_data["sw_Y_dP_pi"] = _avg3((sw_q * Y_f_j).unsqueeze(2) * dP_pi_q)
                jac_data["Y_P_pi"] = _avg3(Y_f_j.unsqueeze(2) * P_pi_q)
                jac_data["kc_P_pi"] = _avg3(kc_q.unsqueeze(2) * P_pi_q)
                jac_data["kc_M1_act"] = _avg3(kc_q.unsqueeze(2) * M1_act_q)

            if has_eta and F_l_j is not None:
                jac_data["Fl_dP_pi"] = _avg3(F_l_j.unsqueeze(2) * dP_pi_q)
                if dyn_beh:
                    q_nds = ek_raw["q_nodes"].to(j_dt)
                    if OBJECTIVE_MODE == "J":
                        i_nds = (1.0 - gamma) / (float(S) * torch.clamp(q_nds, min=1e-12))
                    else:
                        i_nds = torch.full_like(q_nds, 1.0 - gamma)
                    dif_q = (i_nds - F_l_j).unsqueeze(1)
                    dP_beh = 0.75 * dP_pi_q if BEHAVIOR_MODE == "B" else dP_mu_beta_q
                    jac_data["dif_dP_mu"] = _avg3(dif_q * dP_beh)

            need_dq_dm = dyn_beh and (has_exact or (has_eta and OBJECTIVE_MODE == "J"))
            dq_dm_b = None
            if has_exact or need_dq_dm:
                inv_den = 1.0 / math.sqrt(1.0 + sigma_pi * sigma_pi)
                if env_idx == 0:
                    z_g = M_pi_j * inv_den
                    dg_dm = (inv_den / math.sqrt(2.0 * math.pi)) * torch.exp(-0.5 * z_g * z_g)
                else:
                    z_g = (env_gpu["direction"].unsqueeze(0) * M_pi_j + env_gpu["bias"].unsqueeze(0)) * inv_den
                    dg_dm = env_gpu["direction"].unsqueeze(0) * (inv_den / math.sqrt(2.0 * math.pi)) * torch.exp(-0.5 * z_g * z_g)
                eye_s = torch.eye(S, dtype=torch.float64, device=device).unsqueeze(0)
                rhs_s = env_gpu["P_diff"].T.unsqueeze(0).expand(S, S, S)
                q_n = ek_raw["q_nodes"].to(j_dt)
                if q_n.ndim == 1:
                    q_n = q_n.unsqueeze(0).expand(K_tot, S)
                q_b = _avg2(q_n)

                if need_dq_dm:
                    ones_s = torch.ones((1, S, S), dtype=torch.float64, device=device) / float(S)
                    res_q = torch.linalg.solve(eye_s - P_mu_b.transpose(1, 2) + ones_s, rhs_s)
                    # The D/T stationary law depends directly on the old behavior field.
                    q_dg_b = _avg2(q_n * (0.75 * dg_dm if BEHAVIOR_MODE == "B" else dnu_dm))
                    dq_dm_b = res_q * q_dg_b.unsqueeze(1)

                if has_exact and f_ex_q is not None:
                    resolvent = torch.linalg.solve(eye_s - gamma * P_pi_b.transpose(1, 2), rhs_s)
                    d_dg_b = _avg2((f_ex_q * q_n) * dg_dm)
                    dd_dm = gamma * resolvent * d_dg_b.unsqueeze(1)
                    f_ex_b = _avg2(f_ex_q)
                    if dq_dm_b is not None:
                        d_beh = -f_ex_b.unsqueeze(2) * dq_dm_b
                        if OBJECTIVE_MODE == "B":
                            d_beh = d_beh + (1.0 - gamma) * torch.linalg.solve(
                                eye_s - gamma * P_pi_b.transpose(1, 2), dq_dm_b
                            )
                        if has_beta:
                            jac_data["J_fstar_mu"] = d_beh / q_b.unsqueeze(2)
                        else:
                            dd_dm = dd_dm + d_beh
                    jac_data["J_fstar"] = dd_dm / q_b.unsqueeze(2)
                else:
                    jac_data["J_fstar"] = None

                if has_eta and OBJECTIVE_MODE == "J" and dq_dm_b is not None:
                    jac_data["J_istar"] = (-(1.0 - gamma) / (float(S) * q_b.square())).unsqueeze(2) * dq_dm_b
                else:
                    jac_data["J_istar"] = None
            else:
                jac_data["J_fstar"] = None
                jac_data["J_istar"] = None

        if cached_pair is not None:
            cached_pair.append({
                "C_nodes": C_nodes,
                "ek_bar": ek_bar,
                "jac_data": jac_data,
                "ek_raw": ek_raw,
                "Q_s": Q_s,
            })

    zmask = env_gpu["zero_mask"].view(1, 1, S) if zero_reward_only else None

    def _m(t_opt: Optional[torch.Tensor], zero_on_exact: bool = True) -> Optional[torch.Tensor]:
        if t_opt is None:
            return None
        if not zero_reward_only:
            return t_opt
        if exact_zero_phase0 and zero_on_exact:
            return torch.zeros_like(t_opt)
        return t_opt * zmask.to(t_opt.dtype)

    idx = torch.arange(S, device=device)
    m2_dt = torch.float64

    if not dyn_beh:
        p_out = p_in @ P_pw[batch_B]
        gw_bar = _m(ek_bar["g_w"], True)
        gw_sp_bar = _m(ek_bar["g_w_sp"], False)
        ga_bar = _m(ek_bar["g_a"], True)
        gy_bar = _m(ek_bar["g_y"], False) if has_y else None
        ge_bar = _m(ek_bar["g_e"], False) if has_eta else None

        q_ww_bar = _m(ek_bar["q_ww"], True)
        q_wa_bar = _m(ek_bar["q_wa"], True)
        q_aa_bar = _m(ek_bar["q_aa"], True)
        q_yy_bar = _m(ek_bar["q_yy"], False) if has_y else None
        q_wy_bar = _m(ek_bar["q_wy"], True) if has_y else None
        q_ay_bar = _m(ek_bar["q_ay"], True) if has_y else None
        q_ee_bar = _m(ek_bar["q_ee"], False) if has_eta else None
        q_we_bar = _m(ek_bar["q_we"], False) if has_eta else None
        q_ae_bar = _m(ek_bar["q_ae"], False) if has_eta else None

        P_step_T = P_step.T.contiguous()
        P_pw_m = P_pw.to(m2_dt)
        p_in_m = p_in.to(m2_dt)
        gw_bm = gw_bar.to(m2_dt)
        gw_sp_bm = gw_sp_bar.to(m2_dt) if gw_sp_bar is not None else None
        ga_bm = ga_bar.to(m2_dt)
        gy_bm = gy_bar.to(m2_dt) if gy_bar is not None else None
        ge_bm = ge_bar.to(m2_dt) if ge_bar is not None else None

        A_bar_k = torch.zeros((S, S, D), dtype=torch.float64, device=device)
        M2_acc_m = torch.zeros((S, D, D), dtype=m2_dt, device=device)

        for k in range(batch_B):
            Fk = P_pw[k]
            Hb_m = P_pw_m[batch_B - 1 - k]

            if k > 0:
                w_Ak_m = p_in_m.view(S, 1, 1) * A_bar_k.to(m2_dt)
                w_Ak_u = w_Ak_m.permute(1, 2, 0).contiguous()
                tg_w = torch.matmul(gw_bm, Hb_m)
                tg_a = torch.matmul(ga_bm, Hb_m)
                cross_w = torch.bmm(w_Ak_u, tg_w.permute(1, 0, 2)).permute(2, 1, 0)
                if gw_sp_bm is not None:
                    sum_wsp = w_Ak_m.reshape(S * S, D).T @ gw_sp_bm.reshape(S * S, S)
                    cross_w = cross_w + Hb_m.T.unsqueeze(1) * sum_wsp.unsqueeze(0)
                cross_a = torch.bmm(w_Ak_u, tg_a.permute(1, 0, 2)).permute(2, 1, 0)
                M2_acc_m[:, :, :S] += cross_w
                M2_acc_m[:, :S, :] += cross_w.transpose(1, 2)
                M2_acc_m[:, :, S : 2 * S] += cross_a
                M2_acc_m[:, S : 2 * S, :] += cross_a.transpose(1, 2)

                if has_y and gy_bm is not None:
                    o_y = off_map["y"]
                    tg_y = torch.matmul(gy_bm, Hb_m)
                    cross_y = torch.bmm(w_Ak_u, tg_y.permute(1, 0, 2)).permute(2, 1, 0)
                    M2_acc_m[:, :, o_y : o_y + S] += cross_y
                    M2_acc_m[:, o_y : o_y + S, :] += cross_y.transpose(1, 2)

                if has_eta and ge_bm is not None:
                    o_e = off_map["eta"]
                    sum_dv = w_Ak_m.reshape(S * S, D).T @ ge_bm.reshape(S * S, S)
                    cross_e = Hb_m.T.unsqueeze(1) * sum_dv.unsqueeze(0)
                    M2_acc_m[:, :, o_e : o_e + S] += cross_e
                    M2_acc_m[:, o_e : o_e + S, :] += cross_e.transpose(1, 2)

            wf_s = (p_in.unsqueeze(1) * Fk).to(m2_dt)
            wf_u = wf_s.T.unsqueeze(1).contiguous()
            E_ww = torch.bmm(wf_u, q_ww_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
            E_wa = torch.bmm(wf_u, q_wa_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
            E_aa = torch.bmm(wf_u, q_aa_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
            M2_acc_m[:, idx, idx] += (E_ww @ Hb_m).T
            d_wa_tu = (E_wa @ Hb_m).T
            M2_acc_m[:, idx, S + idx] += d_wa_tu
            M2_acc_m[:, S + idx, idx] += d_wa_tu
            M2_acc_m[:, S + idx, S + idx] += (E_aa @ Hb_m).T

            if has_y and q_yy_bar is not None and q_wy_bar is not None and q_ay_bar is not None:
                o_y = off_map["y"]
                E_yy = torch.bmm(wf_u, q_yy_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
                E_wy = torch.bmm(wf_u, q_wy_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
                E_ay = torch.bmm(wf_u, q_ay_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
                M2_acc_m[:, o_y + idx, o_y + idx] += (E_yy @ Hb_m).T
                d_wy = (E_wy @ Hb_m).T
                d_ay = (E_ay @ Hb_m).T
                M2_acc_m[:, idx, o_y + idx] += d_wy
                M2_acc_m[:, o_y + idx, idx] += d_wy
                M2_acc_m[:, S + idx, o_y + idx] += d_ay
                M2_acc_m[:, o_y + idx, S + idx] += d_ay

            if has_eta and q_ee_bar is not None and q_we_bar is not None and q_ae_bar is not None:
                o_e = off_map["eta"]
                E_ee = torch.bmm(wf_u, q_ee_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
                E_we = torch.bmm(wf_u, q_we_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
                E_ae = torch.bmm(wf_u, q_ae_bar.to(m2_dt).permute(1, 0, 2)).squeeze(1)
                E_ee_v = torch.sum(E_ee, dim=0)
                M2_acc_m[:, o_e + idx, o_e + idx] += (Hb_m * E_ee_v.unsqueeze(1)).T
                we_tuv = E_we.unsqueeze(0) * Hb_m.T.unsqueeze(1)
                ae_tuv = E_ae.unsqueeze(0) * Hb_m.T.unsqueeze(1)
                M2_acc_m[:, :S, o_e : o_e + S] += we_tuv
                M2_acc_m[:, o_e : o_e + S, :S] += we_tuv.transpose(1, 2)
                M2_acc_m[:, S : 2 * S, o_e : o_e + S] += ae_tuv
                M2_acc_m[:, o_e : o_e + S, S : 2 * S] += ae_tuv.transpose(1, 2)

            A_next = (
                P_step_T @ A_bar_k.permute(1, 0, 2).reshape(S, S * D)
            ).reshape(S, S, D).permute(1, 0, 2).contiguous()
            A_next[:, :, :S] += (Fk.unsqueeze(2) * gw_bar).transpose(1, 2)
            if gw_sp_bar is not None:
                A_next[:, idx, idx] += torch.bmm(Fk.unsqueeze(1), gw_sp_bar).squeeze(1)
            A_next[:, :, S : 2 * S] += (Fk.unsqueeze(2) * ga_bar).transpose(1, 2)
            if has_y and gy_bar is not None:
                o_y = off_map["y"]
                A_next[:, :, o_y : o_y + S] += (Fk.unsqueeze(2) * gy_bar).transpose(1, 2)
            if has_eta and ge_bar is not None:
                o_e = off_map["eta"]
                A_next[:, idx, o_e + idx] += torch.bmm(Fk.unsqueeze(1), ge_bar).squeeze(1)
            A_bar_k = A_next

        if (not is_det) and batch_B > 1 and Q_s > 1:
            K_q = S * Q_s
            s0_q = torch.arange(S, device=device).repeat_interleave(Q_s)
            w_q_d = (p_in / float(Q_s)).repeat_interleave(Q_s).to(m2_dt)
            gw_fd = (_m(ek_raw["g_w"], True).to(torch.float64).reshape(S, Q_s, S, S) - gw_bar.unsqueeze(1)).reshape(K_q, S, S).to(m2_dt)
            ga_fd = (_m(ek_raw["g_a"], True).to(torch.float64).reshape(S, Q_s, S, S) - ga_bar.unsqueeze(1)).reshape(K_q, S, S).to(m2_dt)
            gw_sp_fd = (
                (_m(ek_raw["g_w_sp"], False).to(torch.float64).reshape(S, Q_s, S, S) - gw_sp_bar.unsqueeze(1)).reshape(K_q, S, S).to(m2_dt)
                if gw_sp_bar is not None else None
            )
            gy_fd = (
                (_m(ek_raw["g_y"], False).to(torch.float64).reshape(S, Q_s, S, S) - gy_bar.unsqueeze(1)).reshape(K_q, S, S).to(m2_dt)
                if (has_y and gy_bar is not None) else None
            )
            ge_fd = (
                (_m(ek_raw["g_e"], False).to(torch.float64).reshape(S, Q_s, S, S) - ge_bar.unsqueeze(1)).reshape(K_q, S, S).to(m2_dt)
                if (has_eta and ge_bar is not None) else None
            )
            P_step_Td = P_step_T.to(m2_dt)

            Af_k = torch.zeros((K_q, S, D), dtype=m2_dt, device=device)
            for k in range(batch_B):
                Fk_q = P_pw_m[k][s0_q]
                Hb_d = P_pw_m[batch_B - 1 - k]
                if k > 0:
                    wAf = w_q_d.view(K_q, 1, 1) * Af_k
                    wAf_u = wAf.permute(1, 2, 0).contiguous()
                    cw = torch.bmm(wAf_u, torch.matmul(gw_fd, Hb_d).permute(1, 0, 2)).permute(2, 1, 0)
                    if gw_sp_fd is not None:
                        swsp = wAf.reshape(K_q * S, D).T @ gw_sp_fd.reshape(K_q * S, S)
                        cw = cw + Hb_d.T.unsqueeze(1) * swsp.unsqueeze(0)
                    ca = torch.bmm(wAf_u, torch.matmul(ga_fd, Hb_d).permute(1, 0, 2)).permute(2, 1, 0)
                    M2_acc_m[:, :, :S] += cw
                    M2_acc_m[:, :S, :] += cw.transpose(1, 2)
                    M2_acc_m[:, :, S : 2 * S] += ca
                    M2_acc_m[:, S : 2 * S, :] += ca.transpose(1, 2)
                    if has_y and gy_fd is not None:
                        o_y = off_map["y"]
                        cy = torch.bmm(wAf_u, torch.matmul(gy_fd, Hb_d).permute(1, 0, 2)).permute(2, 1, 0)
                        M2_acc_m[:, :, o_y : o_y + S] += cy
                        M2_acc_m[:, o_y : o_y + S, :] += cy.transpose(1, 2)
                    if has_eta and ge_fd is not None:
                        o_e = off_map["eta"]
                        sdv = wAf.reshape(K_q * S, D).T @ ge_fd.reshape(K_q * S, S)
                        ce = Hb_d.T.unsqueeze(1) * sdv.unsqueeze(0)
                        M2_acc_m[:, :, o_e : o_e + S] += ce
                        M2_acc_m[:, o_e : o_e + S, :] += ce.transpose(1, 2)

                if k < batch_B - 1:
                    Af_next = (
                        P_step_Td @ Af_k.permute(1, 0, 2).reshape(S, K_q * D)
                    ).reshape(S, K_q, D).permute(1, 0, 2).contiguous()
                    Af_next[:, :, :S] += (Fk_q.unsqueeze(2) * gw_fd).transpose(1, 2)
                    if gw_sp_fd is not None:
                        Af_next[:, idx, idx] += torch.bmm(Fk_q.unsqueeze(1), gw_sp_fd).squeeze(1)
                    Af_next[:, :, S : 2 * S] += (Fk_q.unsqueeze(2) * ga_fd).transpose(1, 2)
                    if has_y and gy_fd is not None:
                        o_y = off_map["y"]
                        Af_next[:, :, o_y : o_y + S] += (Fk_q.unsqueeze(2) * gy_fd).transpose(1, 2)
                    if has_eta and ge_fd is not None:
                        o_e = off_map["eta"]
                        Af_next[:, idx, o_e + idx] += torch.bmm(Fk_q.unsqueeze(1), ge_fd).squeeze(1)
                    Af_k = Af_next

        F_B_s0 = P_pw[batch_B]
        H_b_pows: Optional[List[torch.Tensor]] = None
        P_dyn_pows: Optional[List[torch.Tensor]] = None
    else:
        K_q = S * Q_s
        s0_q = idx.repeat_interleave(Q_s)
        m_idx = torch.arange(K_q, device=device)
        P_m_step = ek_raw["P_mu_nodes"].to(m2_dt)
        if zero_reward_only:
            P_m_step = P_m_step * zmask.to(m2_dt)
        eye_m = torch.eye(S, dtype=m2_dt, device=device).unsqueeze(0).expand(K_q, S, S)

        chunk_stride = 8
        use_chunked_hm = batch_B > 12
        H_m_pows_opt: Optional[List[torch.Tensor]] = None
        H_m_ckpts: Dict[int, torch.Tensor] = {}
        Fk_m_list: List[torch.Tensor] = []
        H_b_pows = []

        if not use_chunked_hm:
            H_m_pows_opt = [eye_m]
            if batch_B >= 1:
                H_m_pows_opt.append(P_m_step)
                for _k in range(2, batch_B + 1):
                    H_m_pows_opt.append(torch.bmm(H_m_pows_opt[-1], P_m_step))
            H_b_pows = [h.reshape(S, Q_s, S, S).mean(dim=1) for h in H_m_pows_opt]
        else:
            cur_hm = eye_m
            for _p in range(batch_B + 1):
                H_b_pows.append(cur_hm.reshape(S, Q_s, S, S).mean(dim=1))
                if _p < batch_B:
                    Fk_m_list.append(cur_hm[m_idx, s0_q, :].clone())
                if _p % chunk_stride == 0:
                    H_m_ckpts[_p // chunk_stride] = cur_hm
                if _p < batch_B:
                    cur_hm = P_m_step if _p == 0 else torch.bmm(cur_hm, P_m_step)
            del cur_hm

        F_B_s0 = H_b_pows[batch_B][idx, idx, :]
        p_out = torch.sum(p_in.unsqueeze(1) * F_B_s0, dim=0)

        if zero_reward_only and exact_zero_phase0 and (not has_eta) and (not has_y) and (not has_beta):
            return (
                p_out,
                torch.zeros((S, D), dtype=torch.float64, device=device),
                torch.zeros((S, D, D), dtype=torch.float64, device=device),
            )

        p_mass = max(float(p_in.sum().item()), 1e-30)
        if not tracked_markov:
            P_dyn_bar = torch.sum((p_in / p_mass).view(S, 1, 1) * H_b_pows[1], dim=0)
            eye_1 = torch.eye(S, dtype=m2_dt, device=device)
            P_dyn_pows = [eye_1]
            for _k in range(batch_B):
                P_dyn_pows.append(P_dyn_pows[-1] @ P_dyn_bar)

        w_m = (p_in / float(Q_s)).repeat_interleave(Q_s).to(m2_dt)

        gw_m = _m(ek_raw["g_w"], True).to(m2_dt)
        gw_sp_m = _m(ek_raw["g_w_sp"], False)
        if gw_sp_m is not None:
            gw_sp_m = gw_sp_m.to(m2_dt)
        ga_m = _m(ek_raw["g_a"], True).to(m2_dt)
        gy_m = _m(ek_raw["g_y"], False).to(m2_dt) if (has_y and ek_raw["g_y"] is not None) else None
        ge_m = _m(ek_raw["g_e"], False).to(m2_dt) if (has_eta and ek_raw["g_e"] is not None) else None

        q_ww_m = _m(ek_raw["q_ww"], True).to(m2_dt)
        q_wa_m = _m(ek_raw["q_wa"], True).to(m2_dt)
        q_aa_m = _m(ek_raw["q_aa"], True).to(m2_dt)
        q_yy_m = _m(ek_raw["q_yy"], False).to(m2_dt) if (has_y and ek_raw["q_yy"] is not None) else None
        q_wy_m = _m(ek_raw["q_wy"], True).to(m2_dt) if (has_y and ek_raw["q_wy"] is not None) else None
        q_ay_m = _m(ek_raw["q_ay"], True).to(m2_dt) if (has_y and ek_raw["q_ay"] is not None) else None
        q_ee_m = _m(ek_raw["q_ee"], False).to(m2_dt) if (has_eta and ek_raw["q_ee"] is not None) else None
        q_we_m = _m(ek_raw["q_we"], False).to(m2_dt) if (has_eta and ek_raw["q_we"] is not None) else None
        q_ae_m = _m(ek_raw["q_ae"], False).to(m2_dt) if (has_eta and ek_raw["q_ae"] is not None) else None

        P_m_T = P_m_step.transpose(1, 2).contiguous()
        A_m_k = torch.zeros((K_q, S, D), dtype=m2_dt, device=device)
        M2_acc_m = torch.zeros((S, D, D), dtype=m2_dt, device=device)

        if tracked_markov and not is_det:
            advance, finish = _tracked_markov_response(
                env_gpu, K_phi, K_psi, p_in, mu_in, W_in, C_nodes, ek_raw,
                alpha_mu, alpha_pi_e0, gamma, delta_m, sigma_pi, sigma_mu,
                eta_w, eta_pi, eta_f, batch_B, zero_reward_only, P_m_step, w_m,
            )
        cur_blk_id = -1
        cur_blk_pows: List[torch.Tensor] = []

        for k in range(batch_B):
            rem_p = batch_B - 1 - k
            if not use_chunked_hm:
                assert H_m_pows_opt is not None
                Fk_m = H_m_pows_opt[k][m_idx, s0_q, :]
                Hb_m = H_m_pows_opt[rem_p]
            else:
                Fk_m = Fk_m_list[k]
                blk_id = rem_p // chunk_stride
                blk_off = rem_p % chunk_stride
                if blk_id != cur_blk_id:
                    cur_blk_pows = [H_m_ckpts[blk_id]]
                    max_off = min(chunk_stride - 1, (batch_B - 1) - blk_id * chunk_stride)
                    for _o in range(max_off):
                        if blk_id == 0 and _o == 0:
                            cur_blk_pows.append(P_m_step)
                        else:
                            cur_blk_pows.append(torch.bmm(cur_blk_pows[-1], P_m_step))
                    cur_blk_id = blk_id
                Hb_m = cur_blk_pows[blk_off]

            if k > 0:
                wA = w_m.view(K_q, 1, 1) * A_m_k
                wA_u = wA.permute(1, 2, 0).contiguous()
                cw = torch.bmm(wA_u, torch.bmm(gw_m, Hb_m).permute(1, 0, 2)).permute(2, 1, 0)
                if gw_sp_m is not None:
                    dwsp = torch.bmm(wA.transpose(1, 2), gw_sp_m)
                    cw = cw + torch.bmm(dwsp.permute(2, 1, 0), Hb_m.permute(1, 0, 2)).permute(2, 1, 0)
                ca = torch.bmm(wA_u, torch.bmm(ga_m, Hb_m).permute(1, 0, 2)).permute(2, 1, 0)
                M2_acc_m[:, :, :S] += cw
                M2_acc_m[:, :S, :] += cw.transpose(1, 2)
                M2_acc_m[:, :, S : 2 * S] += ca
                M2_acc_m[:, S : 2 * S, :] += ca.transpose(1, 2)
                if has_y and gy_m is not None:
                    o_y = off_map["y"]
                    cy = torch.bmm(wA_u, torch.bmm(gy_m, Hb_m).permute(1, 0, 2)).permute(2, 1, 0)
                    M2_acc_m[:, :, o_y : o_y + S] += cy
                    M2_acc_m[:, o_y : o_y + S, :] += cy.transpose(1, 2)
                if has_eta and ge_m is not None:
                    o_e = off_map["eta"]
                    de = torch.bmm(wA.transpose(1, 2), ge_m)
                    ce = torch.bmm(de.permute(2, 1, 0), Hb_m.permute(1, 0, 2)).permute(2, 1, 0)
                    M2_acc_m[:, :, o_e : o_e + S] += ce
                    M2_acc_m[:, o_e : o_e + S, :] += ce.transpose(1, 2)

            wf_m = (w_m.unsqueeze(1) * Fk_m).unsqueeze(2)
            M2_acc_m[:, idx, idx] += torch.sum(wf_m * torch.bmm(q_ww_m, Hb_m), dim=0).T
            d_wa_tu = torch.sum(wf_m * torch.bmm(q_wa_m, Hb_m), dim=0).T
            M2_acc_m[:, idx, S + idx] += d_wa_tu
            M2_acc_m[:, S + idx, idx] += d_wa_tu
            M2_acc_m[:, S + idx, S + idx] += torch.sum(wf_m * torch.bmm(q_aa_m, Hb_m), dim=0).T

            if has_y and q_yy_m is not None and q_wy_m is not None and q_ay_m is not None:
                o_y = off_map["y"]
                M2_acc_m[:, o_y + idx, o_y + idx] += torch.sum(wf_m * torch.bmm(q_yy_m, Hb_m), dim=0).T
                d_wy = torch.sum(wf_m * torch.bmm(q_wy_m, Hb_m), dim=0).T
                d_ay = torch.sum(wf_m * torch.bmm(q_ay_m, Hb_m), dim=0).T
                M2_acc_m[:, idx, o_y + idx] += d_wy
                M2_acc_m[:, o_y + idx, idx] += d_wy
                M2_acc_m[:, S + idx, o_y + idx] += d_ay
                M2_acc_m[:, o_y + idx, S + idx] += d_ay

            if has_eta and q_ee_m is not None and q_we_m is not None and q_ae_m is not None:
                o_e = off_map["eta"]
                e_ee_mv = torch.bmm(wf_m.transpose(1, 2), q_ee_m).squeeze(1)
                M2_acc_m[:, o_e + idx, o_e + idx] += torch.sum(e_ee_mv.unsqueeze(2) * Hb_m, dim=0).T
                we_vku = (wf_m * q_we_m).permute(2, 0, 1).contiguous()
                ae_vku = (wf_m * q_ae_m).permute(2, 0, 1).contiguous()
                hb_vtk = Hb_m.permute(1, 2, 0).contiguous()
                we_tuv = torch.bmm(hb_vtk, we_vku).permute(1, 2, 0)
                ae_tuv = torch.bmm(hb_vtk, ae_vku).permute(1, 2, 0)
                M2_acc_m[:, :S, o_e : o_e + S] += we_tuv
                M2_acc_m[:, o_e : o_e + S, :S] += we_tuv.transpose(1, 2)
                M2_acc_m[:, S : 2 * S, o_e : o_e + S] += ae_tuv
                M2_acc_m[:, o_e : o_e + S, S : 2 * S] += ae_tuv.transpose(1, 2)

            if tracked_markov and not is_det:
                advance(k, Fk_m, A_m_k, gw_m, ga_m, ge_m)
            A_next = torch.bmm(P_m_T, A_m_k)
            A_next[:, :, :S] += (Fk_m.unsqueeze(2) * gw_m).transpose(1, 2)
            if gw_sp_m is not None:
                A_next[:, idx, idx] += torch.bmm(Fk_m.unsqueeze(1), gw_sp_m).squeeze(1)
            A_next[:, :, S : 2 * S] += (Fk_m.unsqueeze(2) * ga_m).transpose(1, 2)
            if has_y and gy_m is not None:
                o_y = off_map["y"]
                A_next[:, :, o_y : o_y + S] += (Fk_m.unsqueeze(2) * gy_m).transpose(1, 2)
            if has_eta and ge_m is not None:
                o_e = off_map["eta"]
                A_next[:, idx, o_e + idx] += torch.bmm(Fk_m.unsqueeze(1), ge_m).squeeze(1)
            A_m_k = A_next

        A_bar_k = A_m_k.reshape(S, Q_s, S, D).mean(dim=1)

    # For tracking, X_next = L X_old + A. All transition/force kernels above
    # use X_old. Only the carried state sees L, including its cross terms
    # with the path weight and A. The Stein derivatives still act on X_old.
    mu_carry, W_left, W_carry = mu_in, W_in, W_in
    if BEHAVIOR_MODE in ("T", "D"):
        rate = float(env_gpu.get("_eta_mu_track", 0.10))
        offset = off_map["theta_mu"]
        mu_carry = _track_old_beta(mu_in, rate, offset, eta_pi)
        W_left = _track_old_beta(W_in.transpose(1, 2), rate, offset, eta_pi).transpose(1, 2)
        W_carry = _track_old_beta(W_left, rate, offset, eta_pi)

    w_AB_bar = (p_in.view(S, 1, 1) * A_bar_k).contiguous()
    M1_out = F_B_s0.T @ (p_in.unsqueeze(1) * mu_carry) + torch.sum(w_AB_bar, dim=0)

    M2_s0 = ((W_carry + mu_carry.unsqueeze(2) * mu_carry.unsqueeze(1)) * p_in.view(S, 1, 1)).contiguous()
    del W_carry
    M2_out = M2_acc_m.to(torch.float64) + (F_B_s0.T @ M2_s0.reshape(S, D * D)).reshape(S, D, D)
    del M2_s0

    c_AB_mean = (mu_carry.T @ w_AB_bar.reshape(S, S * D)).reshape(D, S, D).permute(1, 0, 2).contiguous()

    if tracked_markov and not is_det:
        c_AB_tot = c_AB_mean + finish(M1_out, M2_out, mu_carry)
    elif not is_det:
        j_dt = jac_data["j_dt"]
        P_pw_j = P_pw.to(j_dt)
        pW_j = (p_in.view(S, 1, 1) * W_left).to(j_dt)
        del W_left
        K_phi_j = K_phi.to(j_dt)
        K_psi_j = K_psi.to(j_dt)
        U_V = torch.matmul(pW_j[:, :, :S], K_phi_j)
        U_M = torch.matmul(pW_j[:, :, S : 2 * S], K_psi_j)
        U_M_mu = (
            torch.matmul(pW_j[:, :, off_map["theta_mu"] : off_map["theta_mu"] + S], K_psi_j)
            if has_beta else None
        )
        U_Y = torch.matmul(pW_j[:, :, off_map["y"] : off_map["y"] + S], K_phi_j) if has_y else None
        U_F = torch.matmul(pW_j[:, :, off_map["eta"] : off_map["eta"] + S], K_psi_j) if has_eta else None

        if dyn_beh and H_b_pows is not None:
            delta_P: Optional[torch.Tensor] = None
            if BEHAVIOR_MODE == "B":
                # Exact analytical Gaussian-convolved probit derivative E[dP_pi/dm | s0]
                _m_bar_s0 = alpha_pi_e0 + (mu_in[:, S : 2 * S] @ K_psi)
                _W_aa_s0 = W_in[:, S : 2 * S, S : 2 * S]
                _var_pi_s0 = torch.einsum("ui,sij,uj->su", K_psi, _W_aa_s0, K_psi).clamp_min(0.0)
                _den_s0 = torch.sqrt(1.0 + sigma_pi * sigma_pi + _var_pi_s0)
                if int(env_gpu["env_idx"]) == 0:
                    _zg_s0 = _m_bar_s0 / _den_s0
                    _dg_s0 = (1.0 / (math.sqrt(2.0 * math.pi) * _den_s0)) * torch.exp(-0.5 * _zg_s0 * _zg_s0)
                else:
                    _dir_s0 = env_gpu["direction"].unsqueeze(0)
                    _bia_s0 = env_gpu["bias"].unsqueeze(0)
                    _zg_s0 = (_dir_s0 * _m_bar_s0 + _bia_s0) / _den_s0
                    _dg_s0 = _dir_s0 * (1.0 / (math.sqrt(2.0 * math.pi) * _den_s0)) * torch.exp(-0.5 * _zg_s0 * _zg_s0)
                _dP_pi_exact = _dg_s0.unsqueeze(2) * env_gpu["P_diff"].unsqueeze(0)
                dP_mu_b = 0.75 * _m(_dP_pi_exact.to(j_dt), False)
                psi_P = torch.zeros((S, S, S), dtype=j_dt, device=device)
                for k in range(batch_B):
                    Fk_s0 = H_b_pows[k][idx, idx, :]
                    Hb_s0 = H_b_pows[batch_B - 1 - k]
                    psi_P += Fk_s0.unsqueeze(2) * torch.bmm(dP_mu_b, Hb_s0)
                delta_P = torch.bmm(U_M, psi_P)
            elif BEHAVIOR_MODE in ("T", "D") and U_M_mu is not None and "dP_mu_beta_b" in jac_data:
                dP_mu_b = _m(jac_data["dP_mu_beta_b"], False)
                psi_P = torch.zeros((S, S, S), dtype=j_dt, device=device)
                for k in range(batch_B):
                    Fk_s0 = H_b_pows[k][idx, idx, :]
                    Hb_s0 = H_b_pows[batch_B - 1 - k]
                    psi_P += Fk_s0.unsqueeze(2) * torch.bmm(dP_mu_b, Hb_s0)
                delta_P = torch.bmm(U_M_mu, psi_P)
            if delta_P is not None:
                M1_out = M1_out + torch.sum(delta_P, dim=0).T
                cross_P = (mu_carry.T @ delta_P.reshape(S, D * S)).reshape(D, D, S).permute(2, 0, 1).contiguous()
                M2_out = M2_out + cross_P + cross_P.transpose(1, 2)

        J_fstar = jac_data["J_fstar"]
        U_fstar = torch.bmm(U_M, J_fstar.transpose(1, 2)) if J_fstar is not None else None
        U_beh = U_M_mu if has_beta else U_M
        if "J_fstar_mu" in jac_data:
            U_fstar = U_fstar + torch.bmm(U_beh, jac_data["J_fstar_mu"].transpose(1, 2))
        J_istar = jac_data.get("J_istar")
        U_istar = torch.bmm(U_beh, J_istar.transpose(1, 2)) if J_istar is not None else None

        def _U_mult(mtype: str) -> Optional[torch.Tensor]:
            if mtype == "learned":
                return U_F
            if mtype == "exact":
                return U_fstar
            return None

        U_kc = _U_mult(KC_MODE)
        U_ka = _U_mult(KA_MODE)
        B_f = float(batch_B)
        P_mu_b = jac_data["P_mu_b"]
        c_AB_stein_j = torch.zeros((S, D, D), dtype=j_dt, device=device)

        def _contract_pre_u_pairs(pairs: List[Tuple[torch.Tensor, torch.Tensor]], zero_exact_flag: bool = True) -> torch.Tensor:
            acc = torch.zeros((S, D, S), dtype=j_dt, device=device)
            for A_u, alpha_raw in pairs:
                alpha = _m(alpha_raw, zero_exact_flag)
                psi = torch.zeros((S, S, S), dtype=j_dt, device=device)
                if dyn_beh and H_b_pows is not None:
                    for k in range(batch_B):
                        Fk_s0 = H_b_pows[k][idx, idx, :]
                        Hb_s0 = H_b_pows[batch_B - 1 - k]
                        psi += Fk_s0.unsqueeze(2) * torch.bmm(alpha, Hb_s0)
                else:
                    for k in range(batch_B):
                        psi += P_pw_j[k].unsqueeze(2) * torch.matmul(alpha, P_pw_j[batch_B - 1 - k])
                Au_uis = A_u.permute(2, 1, 0).contiguous()
                psi_ust = psi.permute(1, 0, 2).contiguous()
                acc += torch.bmm(Au_uis, psi_ust).permute(2, 1, 0)
            return acc

        def _contract_pre_v(B_v: torch.Tensor, beta_raw: torch.Tensor, zero_exact_flag: bool = True) -> torch.Tensor:
            beta = _m(beta_raw, zero_exact_flag)
            Bv_vis = B_v.permute(2, 1, 0).contiguous()
            acc = torch.zeros((S, D, S), dtype=j_dt, device=device)
            for k in range(batch_B):
                Fk_use = H_b_pows[k][idx, idx, :] if (dyn_beh and H_b_pows is not None) else P_pw_j[k]
                Hb_mat = P_dyn_pows[batch_B - 1 - k] if (dyn_beh and P_dyn_pows is not None) else P_pw_j[batch_B - 1 - k]
                fb_vsu = (Fk_use.unsqueeze(2) * beta).permute(2, 0, 1).contiguous()
                G_viu = torch.bmm(Bv_vis, fb_vsu)
                Hb_T = Hb_mat.T.contiguous()
                acc += (Hb_T @ G_viu.reshape(S, D * S)).reshape(S, D, S)
            return acc

        def _contract_post_v(
            u_pairs: List[Tuple[torch.Tensor, torch.Tensor]],
            v_pairs: List[Tuple[torch.Tensor, torch.Tensor]],
            zero_exact_flag: bool = False,
        ) -> torch.Tensor:
            acc = torch.zeros((S, D, S), dtype=j_dt, device=device)
            if dyn_beh and H_b_pows is not None:
                m_u = [(A_u, _m(al, zero_exact_flag)) for A_u, al in u_pairs]
                m_v = [(B_v, _m(be, zero_exact_flag)) for B_v, be in v_pairs]
                for k in range(batch_B):
                    Fk_s0 = H_b_pows[k][idx, idx, :]
                    Hb_s0 = H_b_pows[batch_B - 1 - k]
                    src_siv = torch.zeros((S, D, S), dtype=j_dt, device=device)
                    for A_u, alpha in m_u:
                        fa_suv = Fk_s0.unsqueeze(2) * alpha
                        src_siv += torch.bmm(A_u, fa_suv)
                    for B_v, beta in m_v:
                        fb_sv = torch.sum(Fk_s0.unsqueeze(2) * beta, dim=1)
                        src_siv += B_v * fb_sv.unsqueeze(1)
                    acc += torch.bmm(
                        src_siv.permute(2, 1, 0).contiguous(),
                        Hb_s0.permute(1, 0, 2).contiguous(),
                    ).permute(2, 1, 0)
                return acc
            m_u_f = [(A_u.permute(1, 0, 2).reshape(D, S * S).contiguous(), _m(al, zero_exact_flag)) for A_u, al in u_pairs]
            m_v_f = [(B_v.permute(2, 1, 0).contiguous(), _m(be, zero_exact_flag)) for B_v, be in v_pairs]
            for k in range(batch_B):
                Fk_j = P_pw_j[k]
                Hb_T = P_pw_j[batch_B - 1 - k].T.contiguous()
                src_iv = torch.zeros((D, S), dtype=j_dt, device=device)
                for Au_flat, alpha in m_u_f:
                    fa_suv = Fk_j.unsqueeze(2) * alpha
                    src_iv += Au_flat @ fa_suv.reshape(S * S, S)
                for Bv_vis, beta in m_v_f:
                    fb_sv = torch.sum(Fk_j.unsqueeze(2) * beta, dim=1)
                    src_iv += torch.bmm(Bv_vis, fb_sv.T.unsqueeze(2)).squeeze(2).T
                acc += Hb_T.unsqueeze(1) * src_iv.unsqueeze(0)
            return acc

        if SOLVER_MODE == "G2" and has_y and U_Y is not None:
            w_u_pairs: List[Tuple[torch.Tensor, torch.Tensor]] = [
                (U_Y, jac_data["sw_P_pi"]),
                (U_M, jac_data["sw_Y_dP_pi"]),
            ]
            if U_kc is not None:
                w_u_pairs.append((U_kc, (eta_w / B_f) * jac_data["Y_P_pi"]))
            c_AB_stein_j[:, :, :S] += _contract_pre_u_pairs(w_u_pairs, True)
        else:
            w_u_pairs = [
                (U_V, -jac_data["sw_P_pi"]),
                (U_M, jac_data["sw_M1_act"]),
            ]
            if U_kc is not None:
                w_u_pairs.append((U_kc, (eta_w / B_f) * jac_data["M1_del_b"]))
            c_AB_stein_j[:, :, :S] += _contract_pre_u_pairs(w_u_pairs, True)
            c_AB_stein_j[:, :, :S] += _contract_pre_v(U_V, gamma * jac_data["sw_P_pi"], True)

        if SOLVER_MODE in ("G2", "TC") and has_y and U_Y is not None:
            wsp_u_pairs: List[Tuple[torch.Tensor, torch.Tensor]] = [
                (U_Y, -gamma * jac_data["sw_P_pi"]),
                (U_M, -gamma * jac_data["sw_Y_dP_pi"]),
            ]
            if U_kc is not None:
                wsp_u_pairs.append((U_kc, -gamma * (eta_w / B_f) * jac_data["Y_P_pi"]))
            c_AB_stein_j[:, :, :S] += _contract_post_v(wsp_u_pairs, [], False)

        a_u_pairs: List[Tuple[torch.Tensor, torch.Tensor]] = [
            (U_V, -jac_data["sa_dP_pi"]),
            (U_M, jac_data["sa_dM1_act"]),
        ]
        if U_ka is not None:
            a_u_pairs.append((U_ka, (eta_pi / B_f) * jac_data["M1_act_b"]))
        c_AB_stein_j[:, :, S : 2 * S] += _contract_pre_u_pairs(a_u_pairs, True)
        c_AB_stein_j[:, :, S : 2 * S] += _contract_pre_v(U_V, gamma * jac_data["sa_dP_pi"], True)

        if has_y and U_Y is not None:
            o_y = off_map["y"]
            sy = eta_y / B_f
            y_u_pairs: List[Tuple[torch.Tensor, torch.Tensor]] = [
                (U_V, -sy * jac_data["kc_P_pi"]),
                (U_M, sy * jac_data["kc_M1_act"]),
                (U_Y, -sy * P_mu_b),
            ]
            if U_kc is not None:
                y_u_pairs.append((U_kc, sy * jac_data["M1_del_b"]))
            c_AB_stein_j[:, :, o_y : o_y + S] += _contract_pre_u_pairs(y_u_pairs, False)
            c_AB_stein_j[:, :, o_y : o_y + S] += _contract_pre_v(U_V, gamma * sy * jac_data["kc_P_pi"], False)

        if has_eta and U_F is not None:
            o_e = off_map["eta"]
            sf = eta_f / B_f
            e_u_pairs: List[Tuple[torch.Tensor, torch.Tensor]] = [
                (U_F, (sf * gamma) * jac_data["P_pi_b"]),
                (U_M, (sf * gamma) * jac_data["Fl_dP_pi"]),
            ]
            if "dif_dP_mu" in jac_data:
                e_u_pairs.append((U_beh, sf * jac_data["dif_dP_mu"]))
            e_v_pairs: List[Tuple[torch.Tensor, torch.Tensor]] = [
                (U_F, -sf * P_mu_b),
            ]
            if U_istar is not None:
                e_v_pairs.append((U_istar, sf * P_mu_b))
            c_AB_stein_j[:, :, o_e : o_e + S] += _contract_post_v(e_u_pairs, e_v_pairs, False)

        c_AB_tot = c_AB_mean + c_AB_stein_j.to(torch.float64)
    else:
        c_AB_tot = c_AB_mean

    M2_out = M2_out + c_AB_tot + c_AB_tot.transpose(1, 2)
    M2_out = 0.5 * (M2_out + M2_out.transpose(1, 2))
    if not (bool(torch.isfinite(p_out).all().item()) and bool(torch.isfinite(M1_out).all().item()) and bool(torch.isfinite(M2_out).all().item())):
        raise FloatingPointError("Non-finite moments in propagate_markov_bridge_runtime")
    return p_out, M1_out, M2_out


@torch.no_grad()
def propagate_iid_gaussian_runtime(
    *,
    env_gpu: Dict[str, Any],
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    Z_nodes: torch.Tensor,
    mu: torch.Tensor,
    W: torch.Tensor,
    alpha_mu: float,
    alpha_pi_e0: float,
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    eta_w: float,
    eta_pi: float,
    eta_y: float,
    eta_f: float,
    batch_B: int,
    zero_reward_only: bool = False,
    deterministic: bool = False,
) -> Tuple[Optional[torch.Tensor], Optional[torch.Tensor], Optional[torch.Tensor]]:
    """
    Exact Nonlinear Batch-B Law of Total Covariance (`Coq eq36`) for i.i.d. state sampling (`SAMPLING_MODE == "I"`)
    across all active movable charge sectors `D = n_sec * S`.
    """
    device = K_phi.device
    sec_names, _ = active_movable_sectors()
    D = len(sec_names) * S
    off_map = {nm: i * S for i, nm in enumerate(sec_names)}
    has_beta = "theta_mu" in off_map
    has_y = "y" in off_map
    has_eta = "eta" in off_map
    q_dist = env_gpu["q"]
    q_zero = float(env_gpu["q_zero_iid"])
    idx = torch.arange(S, device=device)

    if zero_reward_only and (not has_eta) and (not has_y) and (not has_beta):
        z_v = torch.zeros(D, dtype=torch.float64, device=device)
        z_m = torch.zeros((D, D), dtype=torch.float64, device=device)
        return z_v, z_m, z_m

    # The tracked Gaussian closure is a function of (mu, W) only. Carrying a
    # nonlinear image of earlier integration nodes introduces higher moments
    # which are absent from that law, even if the node covariance matches W.
    use_dyn_fiber = (BEHAVIOR_MODE == "B") and (not zero_reward_only) and (not bool(env_gpu.get("has_zero_atom", False)))
    fib_prev = env_gpu.get("_iid_dyn_fibers") if use_dyn_fiber else None
    mu_prev = env_gpu.get("_iid_dyn_mu") if use_dyn_fiber else None
    fiber_synced = (
        use_dyn_fiber
        and (not deterministic)
        and isinstance(fib_prev, torch.Tensor)
        and isinstance(mu_prev, torch.Tensor)
        and fib_prev.ndim == 2
        and fib_prev.shape[1] == D
        and mu_prev.shape == mu.shape
        and float(torch.trace(W).item()) >= 1e-30
        and float(torch.linalg.norm(mu_prev - mu).item()) <= 1e-6 * (1.0 + float(torch.linalg.norm(mu).item()))
    )

    if deterministic or not bool(torch.any(W)):
        C_nodes = mu.unsqueeze(0)
    elif fiber_synced and fib_prev is not None:
        C_nodes = fib_prev
    else:
        L = batch_psd_factor_torch(W)
        C_nodes = mu.unsqueeze(0) + Z_nodes @ L.T

    K_cnt = C_nodes.shape[0]
    V_w = C_nodes[:, :S] @ K_phi
    M_pi = alpha_pi_e0 + (C_nodes[:, S : 2 * S] @ K_psi)
    if has_beta:
        o_m = off_map["theta_mu"]
        M_mu = alpha_mu * delta_m + (C_nodes[:, o_m : o_m + S] @ K_psi)
    else:
        M_mu = torch.full_like(M_pi, alpha_mu * delta_m)
    Y_f = (C_nodes[:, off_map["y"] : off_map["y"] + S] @ K_phi) if has_y else None
    F_l = (1.0 + C_nodes[:, off_map["eta"] : off_map["eta"] + S] @ K_psi) if has_eta else None

    ek = eval_conditional_edge_kernels_runtime(
        env_gpu, gamma, sigma_pi, sigma_mu, eta_w, eta_pi, eta_y, eta_f, 1,
        V_w, M_pi, M_mu, Y_f, F_l, need_p2=True,
    )
    q_nodes_raw = ek["q_nodes"]
    q_nodes = q_nodes_raw.unsqueeze(0).expand(K_cnt, S) if q_nodes_raw.ndim == 1 else q_nodes_raw
    if zero_reward_only:
        P_mu_n = ek["P_mu_nodes"]
        if P_mu_n.shape[0] == 1:
            P_mu_n = P_mu_n.expand(K_cnt, S, S)
        qz_nodes = torch.sum(q_nodes * torch.matmul(P_mu_n, env_gpu["zero_mask"]), dim=1).clamp_min(1e-30)
    else:
        qz_nodes = None

    B1_nodes = torch.zeros((K_cnt, D), dtype=torch.float64, device=device)
    if zero_reward_only and qz_nodes is not None:
        zmask = env_gpu["zero_mask"].view(1, 1, S)
        inv_qz_v = (1.0 / qz_nodes).unsqueeze(1)
        if has_y and ek["g_y"] is not None:
            o_y = off_map["y"]
            B1_nodes[:, o_y : o_y + S] = inv_qz_v * q_nodes * torch.sum(ek["g_y"] * zmask, dim=2)
        if has_eta and ek["g_e"] is not None:
            o_e = off_map["eta"]
            B1_nodes[:, o_e : o_e + S] = inv_qz_v * torch.einsum("ms,msv->mv", q_nodes, ek["g_e"] * zmask)
    else:
        B1_nodes[:, :S] = q_nodes * torch.sum(ek["g_w"], dim=2)
        if ek["g_w_sp"] is not None:
            B1_nodes[:, :S] += torch.einsum("ms,msv->mv", q_nodes, ek["g_w_sp"])
        B1_nodes[:, S : 2 * S] = q_nodes * torch.sum(ek["g_a"], dim=2)
        if has_y and ek["g_y"] is not None:
            o_y = off_map["y"]
            B1_nodes[:, o_y : o_y + S] = q_nodes * torch.sum(ek["g_y"], dim=2)
        if has_eta and ek["g_e"] is not None:
            o_e = off_map["eta"]
            B1_nodes[:, o_e : o_e + S] = torch.einsum("ms,msv->mv", q_nodes, ek["g_e"])

    b_bar = B1_nodes.mean(dim=0)
    if K_cnt > 1:
        dC = C_nodes - mu.unsqueeze(0)
        dB = B1_nodes - b_bar.unsqueeze(0)
        R_cb = (dC.T @ dB) / float(K_cnt)
        Sigma_bb = (dB.T @ dB) / float(K_cnt)
    else:
        R_cb = torch.zeros((D, D), dtype=torch.float64, device=device)
        Sigma_bb = torch.zeros((D, D), dtype=torch.float64, device=device)

    Q1_bar = torch.zeros((D, D), dtype=torch.float64, device=device)
    if zero_reward_only and qz_nodes is not None:
        zmask = env_gpu["zero_mask"].view(1, 1, S)
        w_qz = q_nodes / qz_nodes.unsqueeze(1)
        if has_y and ek["q_yy"] is not None:
            o_y = off_map["y"]
            Q1_bar[o_y + idx, o_y + idx] = torch.sum(w_qz * torch.sum(ek["q_yy"] * zmask, dim=2), dim=0) / float(K_cnt)
        if has_eta and ek["q_ee"] is not None:
            o_e = off_map["eta"]
            Q1_bar[o_e + idx, o_e + idx] = torch.einsum("ms,msv->v", w_qz, ek["q_ee"] * zmask) / float(K_cnt)
    else:
        Q1_bar[idx, idx] = torch.sum(q_nodes * torch.sum(ek["q_ww"], dim=2), dim=0) / float(K_cnt)
        qwa_d = torch.sum(q_nodes * torch.sum(ek["q_wa"], dim=2), dim=0) / float(K_cnt)
        Q1_bar[idx, S + idx] = qwa_d
        Q1_bar[S + idx, idx] = qwa_d
        Q1_bar[S + idx, S + idx] = torch.sum(q_nodes * torch.sum(ek["q_aa"], dim=2), dim=0) / float(K_cnt)
        if has_y and ek["q_yy"] is not None and ek["q_wy"] is not None and ek["q_ay"] is not None:
            o_y = off_map["y"]
            Q1_bar[o_y + idx, o_y + idx] = torch.sum(q_nodes * torch.sum(ek["q_yy"], dim=2), dim=0) / float(K_cnt)
            qwy_d = torch.sum(q_nodes * torch.sum(ek["q_wy"], dim=2), dim=0) / float(K_cnt)
            qay_d = torch.sum(q_nodes * torch.sum(ek["q_ay"], dim=2), dim=0) / float(K_cnt)
            Q1_bar[idx, o_y + idx] = qwy_d
            Q1_bar[o_y + idx, idx] = qwy_d
            Q1_bar[S + idx, o_y + idx] = qay_d
            Q1_bar[o_y + idx, S + idx] = qay_d
        if has_eta and ek["q_ee"] is not None and ek["q_we"] is not None and ek["q_ae"] is not None:
            o_e = off_map["eta"]
            Q1_bar[o_e + idx, o_e + idx] = torch.einsum("ms,msv->v", q_nodes, ek["q_ee"]) / float(K_cnt)
            qwe_blk = torch.einsum("ms,msv->sv", q_nodes, ek["q_we"]) / float(K_cnt)
            qae_blk = torch.einsum("ms,msv->sv", q_nodes, ek["q_ae"]) / float(K_cnt)
            Q1_bar[:S, o_e : o_e + S] = qwe_blk
            Q1_bar[o_e : o_e + S, :S] = qwe_blk.T
            Q1_bar[S : 2 * S, o_e : o_e + S] = qae_blk
            Q1_bar[o_e : o_e + S, S : 2 * S] = qae_blk.T

    B_f = float(batch_B)
    step_cov = (Q1_bar - torch.outer(b_bar, b_bar)) / B_f + ((B_f - 1.0) / B_f) * Sigma_bb
    step_cov = 0.5 * (step_cov + step_cov.T)
    if BEHAVIOR_MODE in ("T", "D"):
        # X' = L X + b(X, sample). Only the old-state legs carry L.
        rate = float(env_gpu.get("_eta_mu_track", 0.10))
        offset = off_map["theta_mu"]
        mu = _track_old_beta(mu, rate, offset, eta_pi)
        W = _track_old_beta(_track_old_beta(W, rate, offset, eta_pi).T, rate, offset, eta_pi).T
        R_cb = _track_old_beta(R_cb.T, rate, offset, eta_pi).T
    mu_next = mu + b_bar
    W_next = 0.5 * ((W + R_cb + R_cb.T + step_cov) + (W + R_cb + R_cb.T + step_cov).T)
    if not (bool(torch.isfinite(mu_next).all()) and bool(torch.isfinite(W_next).all())):
        return None, None, None

    if use_dyn_fiber:
        K_fib = 4 * D + 64
        if K_cnt == 1:
            L_init = batch_psd_factor_torch(project_psd_sym_torch(W_next))
            Z_init = build_whitened_antithetic_nodes(K_fib, D, device, seed=20260303 + 131 + D * 17)
            C_next_fib = mu_next.unsqueeze(0) + (Z_init @ L_init.T)
            if bool(torch.isfinite(C_next_fib).all()):
                env_gpu["_iid_dyn_fibers"] = C_next_fib
                env_gpu["_iid_dyn_mu"] = mu_next.clone()
                env_gpu["_iid_dyn_step"] = 1
        elif K_cnt == K_fib:
            Sig_innov = project_psd_sym_torch((Q1_bar - torch.outer(b_bar, b_bar) - Sigma_bb) / B_f)
            L_in = batch_psd_factor_torch(Sig_innov)
            step_id = int(env_gpu.get("_iid_dyn_step", 1)) + 1
            gen_z = torch.Generator(device="cpu").manual_seed(20260303 + step_id * 131 + D * 17)
            Z_raw = torch.randn((K_cnt, D), dtype=torch.float64, generator=gen_z).to(device=device)
            ones_col = torch.ones((K_cnt, 1), dtype=torch.float64, device=device)
            dC_f = C_nodes - mu.unsqueeze(0)
            dB_f = B1_nodes - b_bar.unsqueeze(0)
            H_mat = torch.cat([ones_col, dC_f, dB_f], dim=1)
            Q_h, _ = torch.linalg.qr(H_mat, mode="reduced")
            Z_perp = Z_raw - Q_h @ (Q_h.T @ Z_raw)
            cov_z = (Z_perp.T @ Z_perp) / float(K_cnt)
            ev_z, uv_z = safe_eigh_torch(0.5 * (cov_z + cov_z.T))
            Z_whit = Z_perp @ ((uv_z * (1.0 / torch.sqrt(torch.clamp(ev_z, min=1e-12))).unsqueeze(0)) @ uv_z.T)
            C_next_fib = C_nodes + B1_nodes + (Z_whit @ L_in.T)
            if bool(torch.isfinite(C_next_fib).all()):
                env_gpu["_iid_dyn_fibers"] = C_next_fib
                env_gpu["_iid_dyn_mu"] = mu_next.clone()
                env_gpu["_iid_dyn_step"] = step_id

    return mu_next, W_next, step_cov


# The full FP64 Bellman map is the fallback on CPUs and unbenchmarked GPUs.
# E2 and E3 have a tridiagonal kernel plus a uniform restart, so the same
# finite sum can be evaluated row by row without materializing dense powers.
_return_kernel = None
try:
    if torch.cuda.is_available() and torch.cuda.get_device_name() in (
        "NVIDIA A100-PCIE-40GB", "NVIDIA GeForce RTX 4090",
    ):
        import triton
        import triton.language as tl

        if hasattr(tl, "gather"):
            @triton.jit
            def _return_kernel(L, C, R, Reward, G, Ans):
                row = tl.program_id(0)
                s = tl.arange(0, 128)
                off = row * 128 + s
                left, center, right = tl.load(L + off), tl.load(C + off), tl.load(R + off)
                reward = tl.load(Reward + off)
                discount, reset = tl.load(G), tl.load(G + 1)
                value = reward
                for t in range(999):
                    u = tl.gather(value, tl.maximum(s - 1, 0), axis=0)
                    w = tl.gather(value, tl.minimum(s + 1, 127), axis=0)
                    value = reward + discount * (
                        center * value + left * u + right * w + reset * tl.sum(value, axis=0)
                    )
                tl.store(Ans + row, tl.sum(value, axis=0) / 128)
except (ImportError, OSError, RuntimeError, ValueError, AttributeError):
    _return_kernel = None


def _sparse_policy_values(env: Dict[str, Any], gate: torch.Tensor, gamma: float) -> Optional[torch.Tensor]:
    global _return_kernel
    if (_return_kernel is None or not gate.is_cuda or gate.dtype != torch.float64
            or gate.device.index != torch.cuda.current_device() or gate.ndim != 2
            or gate.shape[1] != 128 or RETURN_HORIZON != 1000 or env["env_idx"] == 0):
        return None
    speed = env["speed"]
    right = speed * (0.1 + 0.8 * gate)
    left = speed - right
    left[:, 0], right[:, -1] = 0.0, 0.0
    center = (1.0 - RESET) * (1.0 - left - right)
    left, right = (1.0 - RESET) * left, (1.0 - RESET) * right
    r = env["rewards"]
    reward = center * r + RESET * r.mean()
    reward[:, 1:] += left[:, 1:] * r[:-1]
    reward[:, :-1] += right[:, :-1] * r[1:]
    params = gate.new_tensor([gamma, RESET / 128])
    values = gate.new_empty(len(gate))
    try:
        _return_kernel[(len(gate),)](left.contiguous(), center.contiguous(), right.contiguous(),
                                     reward.contiguous(), params, values, num_warps=1)
    except (ImportError, OSError, RuntimeError, ValueError, AttributeError):
        _return_kernel = None
        return None
    return values


def evaluate_policy_returns_macro_torch(
    env_gpu: Dict[str, Any],
    m_pi_samples: torch.Tensor,
    sigma_pi: float,
    gamma: float = RETURN_GAMMA,
    weights: Optional[torch.Tensor] = None,
    *,
    mixture: bool = False,
) -> float:
    """Uniform-start, finite discounted sum. The evaluation discount is independent of training."""
    scale = math.sqrt(1.0 + sigma_pi ** 2)
    direction, bias = env_gpu["direction"], env_gpu["bias"]
    gate = torch.special.ndtr((direction * m_pi_samples + bias) / scale)
    if mixture:
        base = env_gpu["delta_m"]
        scale0 = math.sqrt(1.0 + env_gpu["sigma_mu"] ** 2)
        gate = 0.75 * gate + 0.25 * torch.special.ndtr((direction * base + bias) / scale0)
    if env_gpu["env_idx"] == 0:
        reward = torch.exp(-0.5 * ((m_pi_samples - env_gpu["states"]) / scale).square()) / scale
        if mixture:
            r0 = torch.exp(-0.5 * ((base - env_gpu["states"]) / scale0).square()) / scale0
            reward = 0.75 * reward + 0.25 * r0
        # E1 distributions are u_minus + f_t du, with f_0=1/2 and
        # f_{t+1}=a f_t+b, so both geometric sums are available directly.
        du = env_gpu["u_plus"] - env_gpu["u_minus"]
        a = 0.75 + 0.25 * (gate @ du)
        stationary = 0.25 * (gate @ env_gpu["u_minus"]) / (1.0 - a)
        mass = (1.0 - gamma ** RETURN_HORIZON) / (1.0 - gamma)
        transient = (1.0 - (gamma * a) ** RETURN_HORIZON) / (1.0 - gamma * a)
        rets = mass * (reward @ env_gpu["u_minus"]) + (
            stationary * mass + (0.5 - stationary) * transient
        ) * (reward @ du)
    elif (sparse := _sparse_policy_values(env_gpu, gate, gamma)) is not None:
        rets = sparse
    else:
        # Evaluate every particle/node. Chunking bounds memory without selecting a subsample.
        chunks = []
        for g in gate.split(512):
            transition = env_gpu["P0"] + g.unsqueeze(-1) * env_gpu["P_diff"]
            block = (transition @ env_gpu["rewards"]).unsqueeze(-1)
            power = gamma * transition
            value = torch.zeros_like(block)
            horizon = RETURN_HORIZON
            while horizon:
                if horizon & 1:
                    value = block + power @ value
                horizon >>= 1
                if horizon:
                    block = block + power @ block
                    power = power @ power
            chunks.append(value.mean(dim=(1, 2)))
        rets = torch.cat(chunks)
    if weights is not None:
        return float((weights @ rets / weights.sum()).item())
    return float(rets.mean().item())


def _root_symmetric(K: torch.Tensor) -> Tuple[torch.Tensor, int]:
    ev, vec = torch.linalg.eigh(0.5 * (K + K.T))
    rank = int((ev > 1.0e-10).sum().item())
    return (vec * ev.clamp_min(0.0).sqrt()) @ vec.T, rank


def _is_tensor_healthy(t: Optional[torch.Tensor]) -> bool:
    if t is None:
        return True
    return bool(torch.isfinite(t).all())


def _tracked_policy_quadrature(
    solver: Any, stats: Dict[str, float],
) -> Tuple[Dict[str, float], torch.Tensor, torch.Tensor, torch.Tensor]:
    """Integrate both tracked policy fields with the same phase and state masses."""
    pi, beta = slice(S, 2 * S), slice(2 * S, 3 * S)
    # Only occupancy ratios require a joint draw. The two returns use marginal laws.
    joint = solver.has_exact and solver.step_num > 1
    if solver.is_markov:
        nodes = solver.Z_state if joint else solver.Z_ret_eval
        phases = [(solver.p1_vec, solver.mu1_mat, solver.W1_ten)]
        if solver.use_two_phase and float(solver.p0_vec.sum().item()) > 1e-20:
            phases.append((solver.p0_vec, solver.mu0_mat, solver.W0_ten))
    else:
        nodes = solver.Z_nodes if joint else solver.Z_ret_iid
        phases = [(solver.p1_sc, solver.mu1_vec, solver.W1_mat)]
        if solver.use_two_phase and solver.p0_sc > 0.0:
            phases.append((solver.p0_sc, solver.mu0_vec, solver.W0_mat))

    fields, weights = [], []
    for mass, mean, cov in phases:
        if joint:
            # Charges are ordered (w, pi, mu, ...). Preserve Cov(pi, mu) in d_pi / q_mu.
            block = slice(S, 3 * S)
            factor = batch_psd_factor_torch(cov[..., block, block])
            draws = mean[..., block].unsqueeze(-2) + nodes[:, block] @ factor.transpose(-1, -2)
            pi_field = draws[..., :S] @ solver.K_psi
            mu_field = draws[..., S:] @ solver.K_psi
        else:
            def marginal(sector: slice) -> torch.Tensor:
                center = mean[..., sector] @ solver.K_psi
                factor = batch_psd_factor_torch(solver.K_psi @ cov[..., sector, sector] @ solver.K_psi)
                return center.unsqueeze(-2) + nodes @ factor.transpose(-1, -2)

            pi_field = marginal(pi)
            mu_field = marginal(beta)
        fields.append(torch.cat((solver.alpha_pi_e0 + pi_field, solver.alpha_mu * solver.b_mu + mu_field), dim=-1).reshape(-1, 2 * S))
        p = torch.as_tensor(mass, device=solver.device, dtype=torch.float64)
        weights.append((p / len(nodes)).repeat_interleave(len(nodes)))

    pair, w = torch.cat(fields), torch.cat(weights)
    if SAMPLING_MODE == "T" and not solver.use_two_phase:
        # A fresh start is independent of the carried state. Collapse repeated
        # quadrature rows only when both policy fields match at every node.
        by_start = pair.reshape(S, len(nodes), 2 * S)
        if torch.equal(by_start, by_start[:1].expand_as(by_start)):
            pair = by_start[0]
            w = w.reshape(S, len(nodes)).sum(0)
    m_pi, m_mu = pair.split(S, dim=1)
    if solver.has_exact:
        ratio = batched_exact_occupancy_gpu(solver.env, m_pi, solver.gamma, solver.sig_pi, M_mu=m_mu)
        stats["exact_norm"] = float((w @ torch.linalg.norm(ratio, dim=1) / w.sum().clamp_min(1e-30)).item())
    return stats, w, m_pi, m_mu


# BEGIN_TRACKED_ROLLOUT_OBSERVATION
def _rollout_observables(
    solver: Any, w_rms: float, th_rms: float,
) -> Tuple[Dict[str, float], torch.Tensor, torch.Tensor, torch.Tensor]:
    """Observe the same joint Gaussian as the next independent-start TD batch."""
    vals, vecs = safe_eigh_torch(solver.Vc)
    root = (vecs * vals.clamp_min(0).sqrt()) @ vecs.T
    # A deterministic coordinate (in particular the first tracker update)
    # has an exactly zero row in both the covariance and its symmetric root.
    fixed = solver.Vc.abs().amax(dim=-1) == 0
    root = root.masked_fill(fixed[:, None] | fixed[None, :], 0.0)
    x = solver.cbar + solver.env["_rollout_nodes"] @ root
    weights = x.new_full((len(x),), 1.0 / len(x))

    def sector(start: int, K: torch.Tensor, offset: float) -> Tuple[float, torch.Tensor]:
        c = x[:, start:start + S]
        field = c @ K
        sq = (c * field).sum(1) + 2.0 * offset * c.sum(1) + offset * offset
        return float(sq.clamp_min(0).sqrt().mean().item()), field + offset

    w_norm, _ = sector(0, solver.K_phi, 0.0)
    th_norm, m_pi = sector(S, solver.K_psi, solver.alpha_pi_e0)
    mu_norm, m_mu = sector(2*S, solver.K_psi, solver.alpha_mu * solver.b_mu)
    stats = {"w_norm": w_norm, "w_rms": w_rms, "theta_norm": th_norm, "theta_rms": th_rms, "mu_norm": mu_norm}
    if solver.has_eta:
        j = slice(3*S, 4*S)
        stats["eta_norm"], _ = sector(3*S, solver.K_psi, 1.0)
        eta_sq = (1.0 + 2.0 * solver.cbar[j].sum() + (solver.Vc[j, j] * solver.K_psi).sum()
                  + solver.cbar[j] @ solver.K_psi @ solver.cbar[j])
        stats["eta_rms"] = float(eta_sq.clamp_min(0).sqrt().item())
    if solver.has_exact:
        ratio = batched_exact_occupancy_gpu(solver.env, m_pi, solver.gamma, solver.sig_pi, M_mu=m_mu)
        stats["exact_norm"] = float(torch.linalg.norm(ratio, dim=1).mean().item())
    return stats, weights, m_pi, m_mu


# END_TRACKED_ROLLOUT_OBSERVATION
@torch.no_grad()
def evaluate_closed_gaussian_observables_runtime(solver: Any) -> Tuple[Dict[str, float], torch.Tensor, torch.Tensor, torch.Tensor]:
    """
    Integrates nonlinear observables (`w_norm`, `theta_norm`, `mu_norm`, `[y_norm]`, `[eta_norm]`,
    `[exact_norm]`) and policy return evaluation points `(w_ret, m_pi_ret, m_mu_ret)` over the
    full DMFT Gaussian field distribution `N(cbar_n, Vc_n)`.
    """
    device = solver.device
    w_sq = float((torch.sum(solver.Vc[:S, :S] * solver.K_phi) + solver.cbar[:S] @ solver.K_phi @ solver.cbar[:S]).clamp_min(0.0).item())
    th_sq = float(
        (
            solver.alpha_pi_e0 ** 2
            + 2.0 * solver.alpha_pi_e0 * torch.sum(solver.cbar[S : 2 * S])
            + torch.sum(solver.Vc[S : 2 * S, S : 2 * S] * solver.K_psi)
            + solver.cbar[S : 2 * S] @ solver.K_psi @ solver.cbar[S : 2 * S]
        ).clamp_min(0.0).item()
    )
    w_rms = math.sqrt(w_sq)
    th_rms = math.sqrt(th_sq)

    if solver.step_num == 0:
        stats: Dict[str, float] = {
            "w_norm": 0.0,
            "w_rms": 0.0,
            "theta_norm": 0.0,
            "theta_rms": 0.0,
            "mu_norm": abs(0.25 * solver.b_mu) if BEHAVIOR_MODE == "B" else abs(solver.b_mu),
        }
        if solver.has_y:
            stats["y_norm"] = 0.0
            stats["y_rms"] = 0.0
        if solver.has_eta:
            stats["eta_norm"] = 1.0
            stats["eta_rms"] = 1.0
        if solver.has_exact:
            stats["exact_norm"] = float(torch.linalg.norm(solver.env["exact_mult"]).item())
        w_one = torch.ones(1, dtype=torch.float64, device=device)
        m_pi0 = torch.zeros((1, S), dtype=torch.float64, device=device)
        m_mu0 = torch.full((1, S), solver.b_mu, dtype=torch.float64, device=device)
        return stats, w_one, m_pi0, m_mu0

    # BEGIN_TRACKED_ROLLOUT_OBSERVATION
    if "_rollout_nodes" in solver.env and BEHAVIOR_MODE == "D":
        return _rollout_observables(solver, w_rms, th_rms)

    # END_TRACKED_ROLLOUT_OBSERVATION
    if solver.is_markov:
        def _state_sector_norm(
            p_vec: torch.Tensor, mu_sec: torch.Tensor, W_sec: torch.Tensor, K_sq: torch.Tensor,
            e0_off: float = 0.0, excess_var_total: float = 0.0,
        ) -> float:
            mass = float(p_vec.sum().item())
            if mass <= 1e-28:
                return 0.0
            if abs(e0_off) <= 1e-30:
                mu_y = mu_sec @ K_sq
                Sig_y = torch.einsum("ab,sbc,cd->sad", K_sq, W_sec, K_sq)
                L_y = batch_psd_factor_torch(Sig_y)
                Y_draws = mu_y.unsqueeze(1) + torch.einsum("qk,sik->sqi", solver.Z_norm_eval, L_y)
                norms_sq = torch.sum(Y_draws * Y_draws, dim=2)
            else:
                L_c = batch_psd_factor_torch(W_sec)
                C_draws = mu_sec.unsqueeze(1) + torch.einsum("qk,sik->sqi", solver.Z_norm_eval, L_c)
                Y_c = torch.matmul(C_draws, K_sq)
                norms_sq = torch.clamp(
                    torch.sum(Y_c * Y_c, dim=2) + 2.0 * e0_off * torch.sum(C_draws, dim=2) + e0_off * e0_off,
                    min=0.0,
                )
            per_state_norm = torch.sqrt(torch.clamp(norms_sq, min=0.0)).mean(dim=1)
            raw_val = float(torch.sum(p_vec * per_state_norm).item())
            if abs(e0_off) <= 1e-30 and excess_var_total > 1e-30:
                w_norm_p = p_vec / mass
                mu_U = float(torch.sum(w_norm_p * norms_sq.mean(dim=1)).item())
                e_U2 = float(torch.sum(w_norm_p * (norms_sq * norms_sq).mean(dim=1)).item())
                var_U_g = max(0.0, e_U2 - mu_U * mu_U)
                raw_val *= gamma_kurtosis_norm_factor(mu_U, var_U_g, excess_var_total / mass)
            return raw_val

        if solver.step_num == 1 and solver.B == 1 and (not solver.has_beta):
            p_init = torch.full((S,), 1.0 / float(S), dtype=torch.float64, device=device)
            w_norm, th_norm = exact_first_step_single_jump_norms_runtime(
                solver.env, solver.gamma, solver.b_mu, solver.sig_pi, solver.sig_mu,
                solver.eta_w, solver.eta_pi, solver.K_phi, solver.K_psi, p_init,
            )
        else:
            w_norm = _state_sector_norm(solver.p1_vec, solver.mu1_mat[:, :S], solver.W1_ten[:, :S, :S], solver.K_phi_sqrt, 0.0, solver.excess_var_Uw)
            th_norm = _state_sector_norm(solver.p1_vec, solver.mu1_mat[:, S : 2 * S], solver.W1_ten[:, S : 2 * S, S : 2 * S], solver.K_psi_sqrt, solver.alpha_pi_e0, solver.excess_var_Uth)
            if solver.use_two_phase and solver.p0_vec is not None and solver.mu0_mat is not None and solver.W0_ten is not None and float(solver.p0_vec.sum().item()) > 1e-28:
                w_norm += _state_sector_norm(solver.p0_vec, solver.mu0_mat[:, :S], solver.W0_ten[:, :S, :S], solver.K_phi_sqrt, 0.0, 0.0)
                th_norm += _state_sector_norm(solver.p0_vec, solver.mu0_mat[:, S : 2 * S], solver.W0_ten[:, S : 2 * S, S : 2 * S], solver.K_psi_sqrt, solver.alpha_pi_e0, 0.0)

        if BEHAVIOR_MODE == "B":
            mu_norm = _state_sector_norm(
                solver.p1_vec, 0.75 * solver.mu1_mat[:, S : 2 * S], (0.75 ** 2) * solver.W1_ten[:, S : 2 * S, S : 2 * S],
                solver.K_psi_sqrt, 0.75 * solver.alpha_pi_e0 + 0.25 * solver.b_mu, 0.0,
            )
            if solver.use_two_phase and solver.p0_vec is not None and solver.mu0_mat is not None and solver.W0_ten is not None and float(solver.p0_vec.sum().item()) > 1e-28:
                mu_norm += _state_sector_norm(
                    solver.p0_vec, 0.75 * solver.mu0_mat[:, S : 2 * S], (0.75 ** 2) * solver.W0_ten[:, S : 2 * S, S : 2 * S],
                    solver.K_psi_sqrt, 0.75 * solver.alpha_pi_e0 + 0.25 * solver.b_mu, 0.0,
                )
        elif solver.has_beta:
            o_m = solver.off_map["theta_mu"]
            mu_norm = _state_sector_norm(
                solver.p1_vec, solver.mu1_mat[:, o_m : o_m + S], solver.W1_ten[:, o_m : o_m + S, o_m : o_m + S],
                solver.K_psi_sqrt, solver.alpha_mu * solver.b_mu, 0.0,
            )
            if solver.use_two_phase and solver.p0_vec is not None and solver.mu0_mat is not None and solver.W0_ten is not None and float(solver.p0_vec.sum().item()) > 1e-28:
                mu_norm += _state_sector_norm(
                    solver.p0_vec, solver.mu0_mat[:, o_m : o_m + S], solver.W0_ten[:, o_m : o_m + S, o_m : o_m + S],
                    solver.K_psi_sqrt, solver.alpha_mu * solver.b_mu, 0.0,
                )
        else:
            mu_norm = abs(solver.b_mu)

        stats = {"w_norm": w_norm, "w_rms": w_rms, "theta_norm": th_norm, "theta_rms": th_rms, "mu_norm": mu_norm}
        if solver.has_y:
            o_y = solver.off_map["y"]
            y_sq = float((torch.sum(solver.Vc[o_y : o_y + S, o_y : o_y + S] * solver.K_phi) + solver.cbar[o_y : o_y + S] @ solver.K_phi @ solver.cbar[o_y : o_y + S]).clamp_min(0.0).item())
            y_n = _state_sector_norm(solver.p1_vec, solver.mu1_mat[:, o_y : o_y + S], solver.W1_ten[:, o_y : o_y + S, o_y : o_y + S], solver.K_phi_sqrt, 0.0, 0.0)
            if solver.use_two_phase and solver.p0_vec is not None and solver.mu0_mat is not None and solver.W0_ten is not None and float(solver.p0_vec.sum().item()) > 1e-28:
                y_n += _state_sector_norm(solver.p0_vec, solver.mu0_mat[:, o_y : o_y + S], solver.W0_ten[:, o_y : o_y + S, o_y : o_y + S], solver.K_phi_sqrt, 0.0, 0.0)
            stats["y_norm"] = y_n
            stats["y_rms"] = math.sqrt(y_sq)
        if solver.has_eta:
            o_e = solver.off_map["eta"]
            eta_sq = float((1.0 + 2.0 * torch.sum(solver.cbar[o_e : o_e + S]) + torch.sum(solver.Vc[o_e : o_e + S, o_e : o_e + S] * solver.K_psi) + solver.cbar[o_e : o_e + S] @ solver.K_psi @ solver.cbar[o_e : o_e + S]).clamp_min(0.0).item())
            eta_n = _state_sector_norm(solver.p1_vec, solver.mu1_mat[:, o_e : o_e + S], solver.W1_ten[:, o_e : o_e + S, o_e : o_e + S], solver.K_psi_sqrt, 1.0, 0.0)
            if solver.use_two_phase and solver.p0_vec is not None and solver.mu0_mat is not None and solver.W0_ten is not None and float(solver.p0_vec.sum().item()) > 1e-28:
                eta_n += _state_sector_norm(solver.p0_vec, solver.mu0_mat[:, o_e : o_e + S], solver.W0_ten[:, o_e : o_e + S, o_e : o_e + S], solver.K_psi_sqrt, 1.0, 0.0)
            stats["eta_norm"] = eta_n
            stats["eta_rms"] = math.sqrt(eta_sq)

        if BEHAVIOR_MODE in ("T", "D"):
            return _tracked_policy_quadrature(solver, stats)
        Q_r = solver.Z_ret_eval.shape[0]
        mu_m1 = solver.alpha_pi_e0 + (solver.mu1_mat[:, S : 2 * S] @ solver.K_psi)
        Sig_m1 = torch.einsum("ab,sbc,cd->sad", solver.K_psi, solver.W1_ten[:, S : 2 * S, S : 2 * S], solver.K_psi)
        L_m1 = batch_psd_factor_torch(Sig_m1)
        M_active = (mu_m1.unsqueeze(1) + torch.einsum("qk,sik->sqi", solver.Z_ret_eval, L_m1)).reshape(S * Q_r, S)
        w_active = (solver.p1_vec / float(Q_r)).repeat_interleave(Q_r)

        if solver.use_two_phase and solver.p0_vec is not None and solver.mu0_mat is not None and solver.W0_ten is not None and float(solver.p0_vec.sum().item()) > 1e-20:
            if solver.exact_zero_phase0 and not solver.has_beta:
                p0_tot = float(solver.p0_vec.sum().item())
                w_ret = torch.cat([torch.tensor([p0_tot], dtype=torch.float64, device=device), w_active], dim=0)
                m_ret = torch.cat([torch.full((1, S), solver.alpha_pi_e0, dtype=torch.float64, device=device), M_active], dim=0)
            else:
                mu_m0 = solver.alpha_pi_e0 + (solver.mu0_mat[:, S : 2 * S] @ solver.K_psi)
                Sig_m0 = torch.einsum("ab,sbc,cd->sad", solver.K_psi, solver.W0_ten[:, S : 2 * S, S : 2 * S], solver.K_psi)
                L_m0 = batch_psd_factor_torch(Sig_m0)
                M_0 = (mu_m0.unsqueeze(1) + torch.einsum("qk,sik->sqi", solver.Z_ret_eval, L_m0)).reshape(S * Q_r, S)
                w_0 = (solver.p0_vec / float(Q_r)).repeat_interleave(Q_r)
                w_ret = torch.cat([w_0, w_active], dim=0)
                m_ret = torch.cat([M_0, M_active], dim=0)
        else:
            w_ret = w_active
            m_ret = M_active
    else:
        def _gauss_norm(mu_s: torch.Tensor, W_s: torch.Tensor, K_sq: torch.Tensor, e0_off: float = 0.0, excess_var: float = 0.0) -> float:
            if abs(e0_off) <= 1e-30:
                mu_y = K_sq @ mu_s
                Sig_y = K_sq @ W_s @ K_sq
                L_y = batch_psd_factor_torch(Sig_y)
                samples = mu_y.unsqueeze(0) + solver.Z_norm_iid @ L_y.T
                norms_sq = torch.sum(samples * samples, dim=1)
                val = float(torch.sqrt(torch.clamp(norms_sq, min=0.0)).mean().item())
                if excess_var > 1e-30:
                    mu_U = float(norms_sq.mean().item())
                    var_U_g = float(norms_sq.var(unbiased=False).item())
                    val *= gamma_kurtosis_norm_factor(mu_U, var_U_g, excess_var)
                return val
            L_c = batch_psd_factor_torch(W_s)
            c_samp = mu_s.unsqueeze(0) + solver.Z_norm_iid @ L_c.T
            y_samp = c_samp @ K_sq
            sq = torch.clamp(torch.sum(y_samp * y_samp, dim=1) + 2.0 * e0_off * torch.sum(c_samp, dim=1) + e0_off * e0_off, min=0.0)
            return float(torch.sqrt(sq).mean().item())

        if solver.step_num == 1 and solver.B == 1 and not solver.has_beta:
            w_norm, th_norm = exact_first_step_single_jump_norms_runtime(
                solver.env, solver.gamma, solver.b_mu, solver.sig_pi, solver.sig_mu,
                solver.eta_w, solver.eta_pi, solver.K_phi, solver.K_psi, solver.env["q"],
            )
        elif BEHAVIOR_MODE != "D" and solver.step_num in (1, 2) and solver.B > 1 and solver.use_two_phase and solver.first_hit_mu is not None and solver.first_hit_W is not None:
            n_tot_tr = solver.step_num * solver.B
            p_hit = max(1.0 - solver.q_zero, 1e-30)
            expected_k_cond = (n_tot_tr * p_hit) / max(solver.p1_sc, 1e-30)
            scale_mu = solver.mu1_vec[: 2 * S] / max(expected_k_cond, 1e-30)
            w_norm = 0.0
            th_norm = 0.0
            per_hit_ex_w = solver.excess_var_Uw / max(n_tot_tr * p_hit, 1e-30)
            per_hit_ex_th = solver.excess_var_Uth / max(n_tot_tr * p_hit, 1e-30)
            for k_hit in range(1, n_tot_tr + 1):
                prob_k = math.comb(n_tot_tr, k_hit) * (p_hit ** k_hit) * (solver.q_zero ** (n_tot_tr - k_hit))
                if prob_k < 1e-15:
                    continue
                w_norm += prob_k * _gauss_norm(float(k_hit) * scale_mu[:S], float(k_hit) * solver.first_hit_W[:S, :S], solver.K_phi_sqrt, 0.0, float(k_hit) * per_hit_ex_w)
                th_norm += prob_k * _gauss_norm(float(k_hit) * scale_mu[S : 2 * S], float(k_hit) * solver.first_hit_W[S : 2 * S, S : 2 * S], solver.K_psi_sqrt, solver.alpha_pi_e0, float(k_hit) * per_hit_ex_th)
        else:
            ex_w = solver.excess_var_Uw / max(solver.p1_sc, 1e-30)
            ex_th = solver.excess_var_Uth / max(solver.p1_sc, 1e-30)
            w_norm = solver.p1_sc * _gauss_norm(solver.mu1_vec[:S], solver.W1_mat[:S, :S], solver.K_phi_sqrt, 0.0, ex_w)
            th_norm = solver.p1_sc * _gauss_norm(solver.mu1_vec[S : 2 * S], solver.W1_mat[S : 2 * S, S : 2 * S], solver.K_psi_sqrt, solver.alpha_pi_e0, ex_th)

        # Even at the zero-reward atom, D moves the actor's intercept.
        if BEHAVIOR_MODE == "D" and solver.use_two_phase:
            th_norm += solver.p0_sc * abs(solver.alpha_pi_e0)

        if BEHAVIOR_MODE == "B":
            mu_norm = solver.p1_sc * _gauss_norm(0.75 * solver.mu1_vec[S : 2 * S], (0.75 ** 2) * solver.W1_mat[S : 2 * S, S : 2 * S], solver.K_psi_sqrt, 0.75 * solver.alpha_pi_e0 + 0.25 * solver.b_mu, 0.0) + solver.p0_sc * abs(0.25 * solver.b_mu)
        elif solver.has_beta:
            o_m = solver.off_map["theta_mu"]
            mu_norm = solver.p1_sc * _gauss_norm(solver.mu1_vec[o_m : o_m + S], solver.W1_mat[o_m : o_m + S, o_m : o_m + S], solver.K_psi_sqrt, solver.alpha_mu * solver.b_mu, 0.0)
            if solver.use_two_phase and solver.p0_sc > 0.0:
                mu_norm += solver.p0_sc * _gauss_norm(solver.mu0_vec[o_m : o_m + S], solver.W0_mat[o_m : o_m + S, o_m : o_m + S], solver.K_psi_sqrt, solver.alpha_mu * solver.b_mu, 0.0)
        else:
            mu_norm = abs(solver.b_mu)

        stats = {"w_norm": w_norm, "w_rms": w_rms, "theta_norm": th_norm, "theta_rms": th_rms, "mu_norm": mu_norm}
        if solver.has_y:
            o_y = solver.off_map["y"]
            y_sq = float((torch.sum(solver.Vc[o_y : o_y + S, o_y : o_y + S] * solver.K_phi) + solver.cbar[o_y : o_y + S] @ solver.K_phi @ solver.cbar[o_y : o_y + S]).clamp_min(0.0).item())
            stats["y_norm"] = solver.p1_sc * _gauss_norm(solver.mu1_vec[o_y : o_y + S], solver.W1_mat[o_y : o_y + S, o_y : o_y + S], solver.K_phi_sqrt, 0.0, 0.0)
            stats["y_rms"] = math.sqrt(y_sq)
        if solver.has_eta:
            o_e = solver.off_map["eta"]
            eta_sq = float((1.0 + 2.0 * torch.sum(solver.cbar[o_e : o_e + S]) + torch.sum(solver.Vc[o_e : o_e + S, o_e : o_e + S] * solver.K_psi) + solver.cbar[o_e : o_e + S] @ solver.K_psi @ solver.cbar[o_e : o_e + S]).clamp_min(0.0).item())
            eta_n = solver.p1_sc * _gauss_norm(solver.mu1_vec[o_e : o_e + S], solver.W1_mat[o_e : o_e + S, o_e : o_e + S], solver.K_psi_sqrt, 1.0, 0.0)
            if solver.use_two_phase and solver.p0_sc > 0.0:
                eta_n += solver.p0_sc * _gauss_norm(solver.mu0_vec[o_e : o_e + S], solver.W0_mat[o_e : o_e + S, o_e : o_e + S], solver.K_psi_sqrt, 1.0, 0.0)
            stats["eta_norm"] = eta_n
            stats["eta_rms"] = math.sqrt(eta_sq)

        if BEHAVIOR_MODE in ("T", "D"):
            return _tracked_policy_quadrature(solver, stats)
        m_bar1 = solver.alpha_pi_e0 + (solver.K_psi @ solver.mu1_vec[S : 2 * S])
        C_mm1 = solver.K_psi @ solver.W1_mat[S : 2 * S, S : 2 * S] @ solver.K_psi
        L_m1 = batch_psd_factor_torch(C_mm1)
        M_act = m_bar1.unsqueeze(0) + solver.Z_ret_iid @ L_m1.T
        Q_r = M_act.shape[0]
        w_act = torch.full((Q_r,), solver.p1_sc / float(Q_r), dtype=torch.float64, device=device)
        if solver.use_two_phase and solver.p0_sc > 0.0:
            w_ret = torch.cat([torch.tensor([solver.p0_sc], dtype=torch.float64, device=device), w_act], dim=0)
            m_ret = torch.cat([torch.full((1, S), solver.alpha_pi_e0, dtype=torch.float64, device=device), M_act], dim=0)
        else:
            w_ret = w_act
            m_ret = M_act

    if solver.has_beta:
        o_m = solver.off_map["theta_mu"]
        m_mu_bar = solver.alpha_mu * solver.b_mu + (solver.K_psi @ solver.cbar[o_m : o_m + S])
        m_mu_ret = m_mu_bar.unsqueeze(0)
    else:
        m_mu_ret = torch.full((1, S), solver.b_mu, dtype=torch.float64, device=device)

    if solver.has_exact:
        w_n = w_ret / torch.clamp(w_ret.sum(), min=1e-30)
        f_ex_tbl = batched_exact_occupancy_gpu(solver.env, m_ret[: min(m_ret.shape[0], 256)], solver.gamma, solver.sig_pi)
        w_sub = w_n[: f_ex_tbl.shape[0]]
        w_sub = w_sub / torch.clamp(w_sub.sum(), min=1e-30)
        stats["exact_norm"] = float(torch.sum(w_sub * torch.linalg.norm(f_ex_tbl, dim=1)).item())

    return stats, w_ret, m_ret, m_mu_ret




class _LockedGaussianRuntimeBase:
    """
    Locked deterministic runtime quadrature & state-buffer infrastructure for `GAUSSIAN_10_STEP`.
    Provides pre-allocated multi-sector moment buffers, whitened antithetic Gauss-Hermite nodes,
    Markov transition powers, linear Behavior-T/D parameter tracking, and observable quadrature,
    while delegating the mathematical DMFT evolution laws (`total_moments` and `step`) entirely
    to the isolated `Agent_Code_MacroDMFT`-synthesized subclass `ClosedGaussianMacroDMFT`.
    """

    def __init__(
        self,
        env_gpu: Dict[str, Any],
        K_phi: torch.Tensor,
        K_psi: torch.Tensor,
        gamma: float,
        delta_m: float,
        sigma_pi: float,
        sigma_mu: float,
        eta_w: float,
        eta_pi: float,
        batch_B: int,
        eta_y: float = 0.15,
        eta_f: float = 0.08,
        eta_mu_track: float = 0.10,
        Q_particles: int = 4096,
        seed_offset: int = 0,
    ):
        self.env = env_gpu
        self.device = K_phi.device
        self.K_phi = K_phi
        self.K_psi = K_psi
        self.K_phi_sqrt, _ = _root_symmetric(K_phi)
        self.K_psi_sqrt, _ = _root_symmetric(K_psi)
        self.gamma = float(gamma)
        self.b_mu = float(delta_m)
        self.sig_pi = float(sigma_pi)
        self.sig_pi2 = float(sigma_pi * sigma_pi)
        self.sig_mu = float(sigma_mu)
        self.sig_mu2 = float(sigma_mu * sigma_mu)
        self.eta_w = float(eta_w)
        self.eta_pi = float(eta_pi)
        self.eta_y = float(eta_y)
        self.eta_f = float(eta_f)
        self.eta_mu_track = float(eta_mu_track)
        if BEHAVIOR_MODE in ("T", "D"):
            self.env = dict(env_gpu, _eta_mu_track=self.eta_mu_track)
        self.B = int(batch_B)

        self.sec_names, self.sec_roles = active_movable_sectors()
        self.off_map = {nm: i * S for i, nm in enumerate(self.sec_names)}
        self.has_beta = "theta_mu" in self.off_map
        self.has_y = "y" in self.off_map
        self.has_eta = "eta" in self.off_map
        self.has_exact = "exact" in (KC_MODE, KA_MODE)
        self.D = len(self.sec_names) * S

        self.alpha_mu = 1.0
        self.alpha_pi_e0 = 0.0
        self.step_num = 0
        self.diverged = False
        self.max_vs = 0.0
        self.max_gap_var = 0.0
        self.max_cond_vs = 0.0
        self.v_crit = float("inf") if BEHAVIOR_MODE == "B" else 0.5 * (2.0 * self.sig_mu2 - self.sig_pi2)
        self.excess_var_Uw = 0.0
        self.excess_var_Uth = 0.0

        self.is_markov = SAMPLING_MODE in ("M", "T")
        if self.is_markov:
            self.env["_bridge_seed"] = 20260707 + seed_offset
            self.env["_bridge_step"] = 0
            q_ps = 16 if int(Q_particles) >= 2048 else max(2, (max(int(Q_particles) // S, 2) // 2) * 2)
            self.q_per_state = q_ps
            P_mu = env_gpu["P_mu"]
            M_Z = env_gpu["M_Z"]
            P_pows = [torch.eye(S, dtype=torch.float64, device=self.device)]
            MZ_pows = [torch.eye(S, dtype=torch.float64, device=self.device)]
            for _ in range(self.B):
                P_pows.append(P_pows[-1] @ P_mu)
                MZ_pows.append(MZ_pows[-1] @ M_Z)
            self.P_pows = torch.stack(P_pows, dim=0)
            self.MZ_pows = torch.stack(MZ_pows, dim=0)
            self.Z_state = build_whitened_antithetic_nodes(q_ps, self.D, self.device, seed=20260707 + seed_offset)
            if (SAMPLING_MODE == "M" and BEHAVIOR_MODE == "D" and SOLVER_MODE == "TD"
                    and OBJECTIVE_MODE == "J" and self.B == 1):
                self.env["_single_edge_nodes"] = build_whitened_antithetic_nodes(
                    2 * self.D + 64, self.D, self.device, seed=20260707 + seed_offset,
                )
            if SAMPLING_MODE == "T" and BEHAVIOR_MODE in ("T", "D") and SOLVER_MODE == "TD":
                self.env["_rollout_nodes"] = build_whitened_antithetic_nodes(
                    2 * self.D + 64, self.D, self.device, seed=20260707 + seed_offset,
                )
            self.Z_norm_eval = build_whitened_antithetic_nodes(min(64, max(16, q_ps * 4)), S, self.device, seed=20260808 + seed_offset)
            self.Z_ret_eval = build_whitened_antithetic_nodes(min(16, max(4, q_ps)), S, self.device, seed=20260909 + seed_offset)

            self.use_two_phase = bool(env_gpu["has_low_reward_phase"]) and (SAMPLING_MODE == "M")
            self.exact_zero_phase0 = bool(env_gpu["has_zero_atom"])
            if self.use_two_phase:
                self.p0_vec = torch.full((S,), 1.0 / float(S), dtype=torch.float64, device=self.device)
                self.mu0_mat = torch.zeros((S, self.D), dtype=torch.float64, device=self.device)
                self.W0_ten = torch.zeros((S, self.D, self.D), dtype=torch.float64, device=self.device)
                self.p1_vec = torch.zeros((S,), dtype=torch.float64, device=self.device)
                self.mu1_mat = torch.zeros((S, self.D), dtype=torch.float64, device=self.device)
                self.W1_ten = torch.zeros((S, self.D, self.D), dtype=torch.float64, device=self.device)
            else:
                self.p0_vec = None
                self.mu0_mat = None
                self.W0_ten = None
                self.p1_vec = torch.full((S,), 1.0 / float(S), dtype=torch.float64, device=self.device)
                self.mu1_mat = torch.zeros((S, self.D), dtype=torch.float64, device=self.device)
                self.W1_ten = torch.zeros((S, self.D, self.D), dtype=torch.float64, device=self.device)
        else:
            q_nd = max(2 * self.D + 64, min(1536, max(64, (int(Q_particles) // 2) * 2)))
            self.Z_nodes = build_whitened_antithetic_nodes(q_nd, self.D, self.device, seed=20260303 + seed_offset)
            self.Z_norm_iid = build_whitened_antithetic_nodes(min(1024, max(128, q_nd)), S, self.device, seed=20260404 + seed_offset)
            self.Z_ret_iid = build_whitened_antithetic_nodes(min(512, max(64, q_nd // 2)), S, self.device, seed=20260405 + seed_offset)
            self.use_two_phase = bool(env_gpu["has_zero_atom"])
            self.q_zero = float(env_gpu["q_zero_iid"]) if self.use_two_phase else 0.0
            self.alpha0 = (self.q_zero ** self.B) if self.use_two_phase else 0.0
            self.p0_sc = 1.0 if self.use_two_phase else 0.0
            self.p1_sc = 0.0 if self.use_two_phase else 1.0
            self.mu0_vec = torch.zeros(self.D, dtype=torch.float64, device=self.device)
            self.W0_mat = torch.zeros((self.D, self.D), dtype=torch.float64, device=self.device)
            self.mu1_vec = torch.zeros(self.D, dtype=torch.float64, device=self.device)
            self.W1_mat = torch.zeros((self.D, self.D), dtype=torch.float64, device=self.device)
            self.first_hit_mu: Optional[torch.Tensor] = None
            self.first_hit_W: Optional[torch.Tensor] = None

        self.cbar, self.Vc = self.total_moments()

    @staticmethod
    def _moments_to_cond(p: torch.Tensor, M1: torch.Tensor, M2: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        tracked = SAMPLING_MODE == "M" and BEHAVIOR_MODE == "D" and SOLVER_MODE == "TD" and OBJECTIVE_MODE == "J"
        p_safe = torch.where(p > 0, p, 1.0) if tracked else torch.clamp(p, min=1e-30)
        mask = (p > (0.0 if tracked else 1e-8)).to(torch.float64)
        mu = (M1 / p_safe.unsqueeze(1)) * mask.unsqueeze(1)
        W_raw = (M2 / p_safe.view(-1, 1, 1)) - mu.unsqueeze(2) * mu.unsqueeze(1)
        W = 0.5 * (W_raw + W_raw.transpose(1, 2)) * mask.view(-1, 1, 1)
        if tracked:
            return mu, W
        idx_d = torch.arange(W.shape[1], device=W.device)
        W[:, idx_d, idx_d] = torch.clamp(W[:, idx_d, idx_d], min=0.0)
        return mu, W

    @torch.no_grad()
    def refresh_dynamic_behavior_kernel(self) -> None:
        """
        Dynamically updates the macroscopic behavior transition kernel `P_{\\mu_n}`,
        stationary law `q_{\\mu_n}`, cumulative law `q_cdf`, interest `i_n(s)`, and
        Markov transition powers `(P_pows, MZ_pows)` / i.i.d. zero-atom rate `(q_zero, alpha0)`
        whenever `BEHAVIOR_MODE in ("B", "T", "D")`, matching `train_kernels.cu:161-168`.
        """
        if BEHAVIOR_MODE == "A":
            return
        Vc_aa = self.Vc[S : 2 * S, S : 2 * S]
        var_pi = torch.sum((self.K_psi @ Vc_aa) * self.K_psi, dim=1).clamp_min(0.0)
        m_pi_bar = self.alpha_pi_e0 + (self.K_psi @ self.cbar[S : 2 * S])
        dir_v = self.env["direction"]
        bias_v = self.env["bias"]

        den_pi = torch.sqrt(1.0 + self.sig_pi2 + var_pi)
        gate_pi = (
            torch.special.ndtr(m_pi_bar / den_pi)
            if int(self.env["env_idx"]) == 0
            else torch.special.ndtr((dir_v * m_pi_bar + bias_v) / den_pi)
        )

        if self.has_beta:
            o_m = self.off_map["theta_mu"]
            Vc_mm = self.Vc[o_m : o_m + S, o_m : o_m + S]
            var_mu = torch.sum((self.K_psi @ Vc_mm) * self.K_psi, dim=1).clamp_min(0.0)
            m_mu_bar = self.alpha_mu * self.b_mu + (self.K_psi @ self.cbar[o_m : o_m + S])
        else:
            var_mu = torch.zeros_like(var_pi)
            m_mu_bar = torch.full_like(m_pi_bar, self.alpha_mu * self.b_mu)

        den_mu = torch.sqrt(1.0 + self.sig_mu2 + var_mu)
        gate_mu = (
            torch.special.ndtr(m_mu_bar / den_mu)
            if int(self.env["env_idx"]) == 0
            else torch.special.ndtr((dir_v * m_mu_bar + bias_v) / den_mu)
        )
        gate_b = (0.75 * gate_pi + 0.25 * gate_mu) if BEHAVIOR_MODE == "B" else gate_mu

        P_mu_new = self.env["P0"] + gate_b.unsqueeze(1) * self.env["P_diff"]
        M_Z_new = P_mu_new * self.env["zero_mask"].unsqueeze(0)
        eye = torch.eye(S, dtype=torch.float64, device=self.device)
        uniform = torch.full((S,), 1.0 / float(S), dtype=torch.float64, device=self.device)
        ones_mat = torch.ones((S, S), dtype=torch.float64, device=self.device) / float(S)
        q_new = torch.linalg.solve(eye - P_mu_new.T + ones_mat, uniform)
        q_new = torch.clamp(q_new, min=1e-15)
        q_new = q_new / q_new.sum()
        q_cdf_new = torch.cumsum(q_new, dim=0)
        q_cdf_new[-1] = 1.0
        interest_new = (
            ((1.0 - self.gamma) * uniform / q_new)
            if OBJECTIVE_MODE == "J"
            else torch.full((S,), 1.0 - self.gamma, dtype=torch.float64, device=self.device)
        )
        q_zero_new = float(torch.dot(q_new, torch.matmul(P_mu_new, self.env["zero_mask"])).item())

        self.env["P_mu"] = P_mu_new
        self.env["M_Z"] = M_Z_new
        self.env["q"] = q_new
        self.env["q_cdf"] = q_cdf_new
        self.env["interest"] = interest_new
        self.env["q_zero_iid"] = q_zero_new

        if self.is_markov:
            P_pows = [eye]
            MZ_pows = [eye]
            for _ in range(self.B):
                P_pows.append(P_pows[-1] @ P_mu_new)
                MZ_pows.append(MZ_pows[-1] @ M_Z_new)
            self.P_pows = torch.stack(P_pows, dim=0)
            self.MZ_pows = torch.stack(MZ_pows, dim=0)
        elif self.use_two_phase:
            if BEHAVIOR_MODE == "D":
                # Until the first positive reward, w and both policy charges
                # are zero. Only the intercepts move. The zero-phase stationary
                # law therefore differs from the full-population law.
                q0, _, _ = batched_behavior_laws_gpu(
                    self.env, torch.full_like(q_new, self.alpha_pi_e0),
                    torch.full_like(q_new, self.alpha_mu * self.b_mu),
                    self.gamma, self.sig_pi, self.sig_mu,
                )
                q_zero_new = float((q0 @ self.env["zero_mask"]).item())
            self.q_zero = q_zero_new
            self.alpha0 = q_zero_new ** self.B

    def _apply_linear_behavior_coupling_on_moments(self) -> None:
        if not self.has_beta:
            return
        # The propagators applied the synchronous map to all old-state moments.
        # Only the two deterministic feature intercepts still need to advance.
        pi_old, mu_old = self.alpha_pi_e0, self.alpha_mu
        if BEHAVIOR_MODE == "D":
            self.alpha_pi_e0 = pi_old + (self.eta_pi * 0.05) * (mu_old * self.b_mu - pi_old)
        self.alpha_mu = (1.0 - self.eta_mu_track) * mu_old + (
            self.eta_mu_track * pi_old / self.b_mu if abs(self.b_mu) > 1e-30 else 0.0
        )

    def _update_vs_diagnostics(self) -> None:
        if self.is_markov:
            self.env["_bridge_step"] = self.step_num
        Vc_aa = self.Vc[S : 2 * S, S : 2 * S]
        var_tot = torch.sum((self.K_psi @ Vc_aa) * self.K_psi, dim=1)
        self.max_vs = max(0.0, float(torch.max(var_tot).item()))
        max_gap_var = self.max_vs
        if BEHAVIOR_MODE in ("T", "D"):
            gap_var = torch.sum((self.K_psi @ _gap_covariance(self.Vc)) * self.K_psi, dim=1)
            max_gap_var = max(0.0, float(gap_var.max().item()))
        self.max_gap_var = max_gap_var
        if SAMPLING_MODE == "M":
            # A mixture has a finite second moment iff every positive-mass component does.
            # At B=1 the edge can only start at its conditioning state. After one
            # transition, E1's proposal and E2/E3's reset give all states positive mass.
            def component_peak(p: torch.Tensor, W: torch.Tensor) -> float:
                gap = _gap_covariance(W)
                if self.B == 1:
                    variances = torch.einsum("si,sij,sj->s", self.K_psi, gap, self.K_psi)
                else:
                    variances = torch.einsum("ia,sab,ib->si", self.K_psi, gap, self.K_psi).amax(1)
                return max(0.0, float(variances.masked_fill(p <= 0, 0.0).max().item()))

            self.max_cond_vs = component_peak(self.p1_vec, self.W1_ten)
            if self.use_two_phase and self.p0_vec is not None and self.W0_ten is not None:
                self.max_cond_vs = max(self.max_cond_vs, component_peak(self.p0_vec, self.W0_ten))
                # BEGIN_TRACKED_MERGE_POLE
                # The next batch can integrate a different Gaussian at each start state.
                # Include its between-phase variance at the current time, before sampling.
                if 0.0 < float(self.p0_vec.sum()) < 1e-4 and float(self.p1_vec.sum()) > 1e-4:
                    p = self.p0_vec + self.p1_vec
                    denom = torch.where(p > 0, p, 1.0)
                    a = (self.p0_vec / denom)[:, None, None]
                    b = (self.p1_vec / denom)[:, None, None]
                    delta = self.mu0_mat - self.mu1_mat
                    merged = a * self.W0_ten + b * self.W1_ten
                    merged.addcmul_(a * b * delta.unsqueeze(2), delta.unsqueeze(1))
                    self.max_cond_vs = max(self.max_cond_vs, component_peak(p, merged))
                # END_TRACKED_MERGE_POLE
        elif SAMPLING_MODE == "I" and self.use_two_phase:
            self.max_cond_vs = 0.0
            for mass, cov in ((self.p0_sc, self.W0_mat), (self.p1_sc, self.W1_mat)):
                if mass > 0.0:
                    variance = ((self.K_psi @ _gap_covariance(cov)) * self.K_psi).sum(1)
                    self.max_cond_vs = max(self.max_cond_vs, float(variance.max().item()))
        else:
            self.max_cond_vs = max_gap_var
        self.refresh_dynamic_behavior_kernel()

    def total_moments(self) -> Tuple[torch.Tensor, torch.Tensor]:
        raise NotImplementedError("Must be implemented by ClosedGaussianMacroDMFT")

    def step(self) -> bool:
        raise NotImplementedError("Must be implemented by ClosedGaussianMacroDMFT")

    @torch.no_grad()
    def predict_observables(self) -> Tuple[Dict[str, float], torch.Tensor, torch.Tensor, torch.Tensor]:
        return evaluate_closed_gaussian_observables_runtime(self)


# === BEGIN_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===
class ClosedGaussianMacroDMFT(_LockedGaussianRuntimeBase):
    """
    Exact Closed Multi-Sector & Two-Phase Macroscopic Dynamical & Noise Matrix Solver
    for `GAUSSIAN_10_STEP` across `SAMPLING_MODE in ("I", "M", "T")` and all active movable
    sectors `("w", "theta_pi", ["theta_mu"], ["y"], ["eta"])`.
    """

    @torch.no_grad()
    def total_moments(self) -> Tuple[torch.Tensor, torch.Tensor]:
        if self.is_markov:
            if self.use_two_phase and self.p0_vec is not None and self.mu0_mat is not None and self.W0_ten is not None:
                cbar_c = self.p0_vec @ self.mu0_mat + self.p1_vec @ self.mu1_mat
                d0 = self.mu0_mat - cbar_c.unsqueeze(0)
                d1 = self.mu1_mat - cbar_c.unsqueeze(0)
                W_bar = torch.einsum("s,sij->ij", self.p0_vec, self.W0_ten) + torch.einsum("s,sij->ij", self.p1_vec, self.W1_ten)
                B_cov = (d0.T @ (d0 * self.p0_vec.unsqueeze(1))) + (d1.T @ (d1 * self.p1_vec.unsqueeze(1)))
                Vc_c = 0.5 * (W_bar + W_bar.T) + 0.5 * (B_cov + B_cov.T)
            else:
                cbar_c = self.p1_vec @ self.mu1_mat
                d1 = self.mu1_mat - cbar_c.unsqueeze(0)
                W_bar = torch.einsum("s,sij->ij", self.p1_vec, self.W1_ten)
                B_cov = d1.T @ (d1 * self.p1_vec.unsqueeze(1))
                Vc_c = 0.5 * (W_bar + W_bar.T) + 0.5 * (B_cov + B_cov.T)
            return cbar_c, project_psd_sym_torch(Vc_c)

        cbar_c = self.p0_sc * self.mu0_vec + self.p1_sc * self.mu1_vec
        d0 = self.mu0_vec - cbar_c
        d1 = self.mu1_vec - cbar_c
        Vc_tot = self.p0_sc * (self.W0_mat + torch.outer(d0, d0)) + self.p1_sc * (self.W1_mat + torch.outer(d1, d1))
        return cbar_c, project_psd_sym_torch(Vc_tot)

    @torch.no_grad()
    def step(self) -> bool:
        if self.diverged:
            return False

        if BEHAVIOR_MODE != "B":
            if self.v_crit <= 0.0:
                self.diverged = True
                return False
            if self.step_num >= 1 and self.max_cond_vs >= self.v_crit:
                self.diverged = True
                return False

        det0 = self.step_num == 0
        kurt_cap = 0.08 * (self.v_crit / 0.68) if math.isfinite(self.v_crit) else 0.08
        if BEHAVIOR_MODE != "D" and self.max_vs < max(0.02, kurt_cap):
            if self.is_markov:
                p_tot_pre = (self.p0_vec + self.p1_vec) if (self.use_two_phase and self.p0_vec is not None) else self.p1_vec
            else:
                p_tot_pre = self.env["q"]
            vb = self.K_phi @ self.cbar[:S]
            mb = self.alpha_pi_e0 + (self.K_psi @ self.cbar[S : 2 * S])
            mmub = self.alpha_mu * self.b_mu + (
                (self.K_psi @ self.cbar[self.off_map["theta_mu"] : self.off_map["theta_mu"] + S])
                if self.has_beta
                else torch.zeros_like(mb)
            )
            fb = (1.0 + self.K_psi @ self.cbar[self.off_map["eta"] : self.off_map["eta"] + S]) if self.has_eta else None
            dvw, dvth = single_step_excess_radial_var_runtime(
                self.env, self.gamma, self.b_mu, self.sig_pi, self.sig_mu,
                self.eta_w, self.eta_pi, self.B, self.K_phi, self.K_psi,
                p_tot_pre, vb, mb, mmub, fb, active_edge_only=self.use_two_phase,
            )
            self.excess_var_Uw += dvw
            self.excess_var_Uth += dvth

        try:
            if self.is_markov:
                if SAMPLING_MODE == "T":
                    cbar_pre, Vc_pre = self.total_moments()
                    p_unif = torch.full((S,), 1.0 / float(S), dtype=torch.float64, device=self.device)
                    mu_unif = cbar_pre.unsqueeze(0).expand(S, self.D).clone()
                    W_unif = Vc_pre.unsqueeze(0).expand(S, self.D, self.D).clone()
                    p_next, M1_next, M2_next = propagate_markov_bridge_runtime(
                        env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi,
                        P_pows=self.P_pows, MZ_pows=self.MZ_pows, Z_state=self.Z_state,
                        p_in=p_unif, mu_in=mu_unif, W_in=W_unif,
                        alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                        gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                        eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                        batch_B=self.B, zero_reward_only=False, deterministic_c0=det0,
                    )
                    self.p1_vec = p_next
                    self.mu1_mat, self.W1_ten = self._moments_to_cond(p_next, M1_next, M2_next)
                elif self.use_two_phase and self.p0_vec is not None and self.mu0_mat is not None and self.W0_ten is not None:
                    p0_mass_pre = float(self.p0_vec.sum().item())
                    if ((not self.exact_zero_phase0) or self.has_eta or self.has_y or self.has_beta) and (0.0 < p0_mass_pre < 1e-4) and (float(self.p1_vec.sum().item()) > 1e-4):
                        M1_m = self.p0_vec.unsqueeze(1) * self.mu0_mat + self.p1_vec.unsqueeze(1) * self.mu1_mat
                        M2_m = (
                            self.p0_vec.view(-1, 1, 1) * (self.W0_ten + torch.einsum("si,sj->sij", self.mu0_mat, self.mu0_mat))
                            + self.p1_vec.view(-1, 1, 1) * (self.W1_ten + torch.einsum("si,sj->sij", self.mu1_mat, self.mu1_mat))
                        )
                        self.p1_vec = self.p0_vec + self.p1_vec
                        self.mu1_mat, self.W1_ten = self._moments_to_cond(self.p1_vec, M1_m, M2_m)
                        self.p0_vec.zero_()
                        self.mu0_mat.zero_()
                        self.W0_ten.zero_()

                    if float(self.p1_vec.sum().item()) > 1e-28:
                        p_11, M1_11, M2_11 = propagate_markov_bridge_runtime(
                            env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi,
                            P_pows=self.P_pows, MZ_pows=self.MZ_pows, Z_state=self.Z_state,
                            p_in=self.p1_vec, mu_in=self.mu1_mat, W_in=self.W1_ten,
                            alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                            gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                            eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                            batch_B=self.B, zero_reward_only=False, deterministic_c0=False,
                        )
                    else:
                        p_11 = torch.zeros(S, dtype=torch.float64, device=self.device)
                        M1_11 = torch.zeros((S, self.D), dtype=torch.float64, device=self.device)
                        M2_11 = torch.zeros((S, self.D, self.D), dtype=torch.float64, device=self.device)

                    if float(self.p0_vec.sum().item()) > 1e-28:
                        det_p0 = det0 or (self.exact_zero_phase0 and (not self.has_eta) and (not self.has_y) and (not self.has_beta))
                        p0_cache: List[Any] = []
                        p_0_all, M1_0_all, M2_0_all = propagate_markov_bridge_runtime(
                            env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi,
                            P_pows=self.P_pows, MZ_pows=self.MZ_pows, Z_state=self.Z_state,
                            p_in=self.p0_vec, mu_in=self.mu0_mat, W_in=self.W0_ten,
                            alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                            gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                            eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                            batch_B=self.B, zero_reward_only=False, deterministic_c0=det_p0, cached_pair=p0_cache,
                        )
                        p_00, M1_00, M2_00 = propagate_markov_bridge_runtime(
                            env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi,
                            P_pows=self.P_pows, MZ_pows=self.MZ_pows, Z_state=self.Z_state,
                            p_in=self.p0_vec, mu_in=self.mu0_mat, W_in=self.W0_ten,
                            alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                            gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                            eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                            batch_B=self.B, zero_reward_only=True, deterministic_c0=det_p0, cached_pair=p0_cache,
                        )
                        p_01 = torch.clamp(p_0_all - p_00, min=0.0)
                        M1_01 = M1_0_all - M1_00
                        M2_01 = M2_0_all - M2_00
                    else:
                        p_00 = torch.zeros(S, dtype=torch.float64, device=self.device)
                        M1_00 = torch.zeros((S, self.D), dtype=torch.float64, device=self.device)
                        M2_00 = torch.zeros((S, self.D, self.D), dtype=torch.float64, device=self.device)
                        p_01 = torch.zeros(S, dtype=torch.float64, device=self.device)
                        M1_01 = torch.zeros((S, self.D), dtype=torch.float64, device=self.device)
                        M2_01 = torch.zeros((S, self.D, self.D), dtype=torch.float64, device=self.device)

                    self.p0_vec = p_00
                    self.mu0_mat, self.W0_ten = self._moments_to_cond(p_00, M1_00, M2_00)
                    self.p1_vec = p_11 + p_01
                    self.mu1_mat, self.W1_ten = self._moments_to_cond(self.p1_vec, M1_11 + M1_01, M2_11 + M2_01)
                else:
                    p_next, M1_next, M2_next = propagate_markov_bridge_runtime(
                        env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi,
                        P_pows=self.P_pows, MZ_pows=self.MZ_pows, Z_state=self.Z_state,
                        p_in=self.p1_vec, mu_in=self.mu1_mat, W_in=self.W1_ten,
                        alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                        gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                        eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                        batch_B=self.B, zero_reward_only=False, deterministic_c0=det0,
                    )
                    self.p1_vec = p_next
                    self.mu1_mat, self.W1_ten = self._moments_to_cond(p_next, M1_next, M2_next)
            else:
                if not self.use_two_phase:
                    mu_n, W_n, _ = propagate_iid_gaussian_runtime(
                        env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi, Z_nodes=self.Z_nodes,
                        mu=self.mu1_vec, W=self.W1_mat, alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                        gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                        eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                        batch_B=self.B, zero_reward_only=False, deterministic=det0,
                    )
                    if mu_n is None or W_n is None:
                        self.diverged = True
                        return False
                    self.mu1_vec, self.W1_mat = mu_n, W_n
                else:
                    if self.p1_sc > 0.0:
                        mu_11, W_11, _ = propagate_iid_gaussian_runtime(
                            env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi, Z_nodes=self.Z_nodes,
                            mu=self.mu1_vec, W=self.W1_mat, alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                            gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                            eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                            batch_B=self.B, zero_reward_only=False, deterministic=False,
                        )
                        if mu_11 is None or W_11 is None:
                            self.diverged = True
                            return False
                        M1_11_v = self.p1_sc * mu_11
                        M2_11_m = self.p1_sc * (W_11 + torch.outer(mu_11, mu_11))
                    else:
                        M1_11_v = torch.zeros(self.D, dtype=torch.float64, device=self.device)
                        M2_11_m = torch.zeros((self.D, self.D), dtype=torch.float64, device=self.device)

                    if self.p0_sc > 0.0:
                        det_p0 = det0 or ((not self.has_eta) and (not self.has_y) and (not self.has_beta))
                        mu_0_all, W_0_all, _ = propagate_iid_gaussian_runtime(
                            env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi, Z_nodes=self.Z_nodes,
                            mu=self.mu0_vec, W=self.W0_mat, alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                            gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                            eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                            batch_B=self.B, zero_reward_only=False, deterministic=det_p0,
                        )
                        if mu_0_all is None or W_0_all is None:
                            self.diverged = True
                            return False
                        mu_00, W_00, _ = propagate_iid_gaussian_runtime(
                            env_gpu=self.env, K_phi=self.K_phi, K_psi=self.K_psi, Z_nodes=self.Z_nodes,
                            mu=self.mu0_vec, W=self.W0_mat, alpha_mu=self.alpha_mu, alpha_pi_e0=self.alpha_pi_e0,
                            gamma=self.gamma, delta_m=self.b_mu, sigma_pi=self.sig_pi, sigma_mu=self.sig_mu,
                            eta_w=self.eta_w, eta_pi=self.eta_pi, eta_y=self.eta_y, eta_f=self.eta_f,
                            batch_B=self.B, zero_reward_only=True, deterministic=det_p0,
                        )
                        if mu_00 is None or W_00 is None:
                            self.diverged = True
                            return False
                        if BEHAVIOR_MODE != "D" and det0 and self.B > 1:
                            p_hit_1 = max(1.0 - self.q_zero, 1e-30)
                            b1_tot = mu_0_all[: 2 * S]
                            Q1_single = float(self.B) * W_0_all[: 2 * S, : 2 * S] + torch.outer(b1_tot, b1_tot)
                            mu_hit1 = b1_tot / (float(self.B) * p_hit_1)
                            M2_hit1 = Q1_single / ((float(self.B) ** 2) * p_hit_1)
                            W_hit1 = M2_hit1 - torch.outer(mu_hit1, mu_hit1)
                            self.first_hit_mu = mu_hit1
                            self.first_hit_W = 0.5 * (W_hit1 + W_hit1.T)

                        p_00_s = self.p0_sc * self.alpha0
                        p_01_s = self.p0_sc * (1.0 - self.alpha0)
                        M1_0_all_v = self.p0_sc * mu_0_all
                        M2_0_all_m = self.p0_sc * (W_0_all + torch.outer(mu_0_all, mu_0_all))
                        M1_00_v = p_00_s * mu_00
                        M2_00_m = p_00_s * (W_00 + torch.outer(mu_00, mu_00))
                        M1_01_v = M1_0_all_v - M1_00_v
                        M2_01_m = M2_0_all_m - M2_00_m
                    else:
                        p_00_s = 0.0
                        p_01_s = 0.0
                        mu_00 = self.mu0_vec
                        W_00 = self.W0_mat
                        M1_01_v = torch.zeros(self.D, dtype=torch.float64, device=self.device)
                        M2_01_m = torch.zeros((self.D, self.D), dtype=torch.float64, device=self.device)

                    p1_next = self.p1_sc + p_01_s
                    mu1_next = (M1_11_v + M1_01_v) / max(p1_next, 1e-30)
                    W1_raw = (M2_11_m + M2_01_m) / max(p1_next, 1e-30) - torch.outer(mu1_next, mu1_next)
                    vals, vecs = safe_eigh_torch(W1_raw)
                    W1_next = (vecs * torch.clamp(vals, min=0.0).unsqueeze(0)) @ vecs.T
                    self.p0_sc, self.mu0_vec, self.W0_mat = p_00_s, mu_00, W_00
                    self.p1_sc, self.mu1_vec, self.W1_mat = p1_next, mu1_next, W1_next

            self._apply_linear_behavior_coupling_on_moments()
        except FloatingPointError:
            self.diverged = True
            return False

        self.step_num += 1
        self.cbar, self.Vc = self.total_moments()
        if not (_is_tensor_healthy(self.cbar) and _is_tensor_healthy(self.Vc)):
            self.diverged = True
            return False
        self._update_vs_diagnostics()
        return True
# === END_AGENT_CLOSED_GAUSSIAN_MACRO_SLOT ===


@torch.no_grad()
def _cramer_quenched_functional_moments(
    z_particles: torch.Tensor, quenched_R: int, has_trace: bool, K_phi: torch.Tensor,
    # BEGIN_NGQ_SCALED_NORMS
    # BEGIN_ROOT_WEIGHT_RETRY
    root_out: Optional[List[torch.Tensor]] = None,
    # END_ROOT_WEIGHT_RETRY
    # END_NGQ_SCALED_NORMS
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Step 11 uses the critic's physical norm and the trace, solely as integration weights."""
    Q = z_particles.shape[0]
    if Q < 2 or quenched_R < 1:
        raise ValueError("Step 11 requires at least two particles and a positive trajectory count")
    q_star = max(0.95, 1.0 - math.log(2.0) / quenched_R)

    # BEGIN_NGQ_SCALED_NORMS
    hinges = []
    # END_NGQ_SCALED_NORMS
    def hinge(x: torch.Tensor) -> torch.Tensor:
        threshold = torch.quantile(x, q_star)
        # BEGIN_NGQ_SCALED_NORMS
        hinges.append(torch.where(x > threshold, x / threshold - 1.0, 0.0))
        # END_NGQ_SCALED_NORMS
        # At a zero quantile, take the right limit in the threshold:
        # zero observations stay at zero hinge, positive ones get zero weight.
        return torch.where(x > threshold, x / threshold - 1.0, 0.0)

    cw = z_particles[:, :S]
    # BEGIN_NGQ_SCALED_NORMS
    # A signed contribution to c^T K c can overflow before cancellation,
    # even when both the norm and its square fit. Scale before multiplying.
    scale = _ngq_row_scale(cw)
    # Keep the existing leading dimension for deterministic GEMM selection.
    scaled = torch.empty_strided(cw.shape, cw.stride(), dtype=cw.dtype, device=cw.device)
    cw = torch.div(cw, scale[:, None], out=scaled)
    # END_NGQ_SCALED_NORMS
    c_norm = ((cw @ K_phi) * cw).sum(dim=1).clamp_min(0.0).sqrt()
    # BEGIN_NGQ_SCALED_NORMS
    c_norm = scale * c_norm
    # END_NGQ_SCALED_NORMS
    raw_w = 1.0 / (1.0 + hinge(c_norm).square() +
                   (hinge(z_particles[:, -1].abs()).square() if has_trace else 0.0))
    # BEGIN_NGQ_SCALED_NORMS
    # A large finite hinge can have a representable inverse square even
    # when its square overflows. Preserve H(x,0)=+inf for positive x.
    h, f = hinges[0], hinges[1] if has_trace else torch.zeros_like(hinges[0])
    peak = torch.maximum(h, f).clamp_min(1.0)
    inv = peak.reciprocal()
    denom = inv.square() + (h * inv).square() + (f * inv).square()
    raw_w = torch.where((raw_w == 0) & torch.isfinite(peak), (inv / denom) * inv, raw_w)
    raw_w = torch.where(torch.isfinite(c_norm), raw_w, torch.nan)
    # END_NGQ_SCALED_NORMS
    weights = raw_w / raw_w.sum()
    # BEGIN_NGQ_SCALED_NORMS
    # BEGIN_ROOT_WEIGHT_RETRY
    # A positive w can round to zero while sqrt(w) * z is representable.
    # A true zero from the zero-quantile rule has an infinite hinge.
    tiny = (weights < torch.finfo(weights.dtype).tiny) & torch.isfinite(peak)
    if bool(tiny.any() | (scale.amin() > 1.0)):
        root = torch.where(tiny, inv / (denom * raw_w.sum()).sqrt(), weights.sqrt())
        if root_out is not None:
            root_out.append(root)
        mean = root @ (z_particles * root[:, None])
        # A constant column has exactly zero variance. Rounding the sum
        # of the weights first can create a large fictitious deviation.
        low, high = torch.aminmax(z_particles, dim=0)
        mean = torch.where(low == high, low, mean)
        centered = (z_particles - mean) * root[:, None]
        cov = (centered.T @ centered) / (1.0 - weights.square().sum())
        return mean, 0.5 * cov + 0.5 * cov.T, weights
    # END_ROOT_WEIGHT_RETRY
    # END_NGQ_SCALED_NORMS
    mean = weights @ z_particles
    centered = z_particles - mean.unsqueeze(0)
    bessel_denom = 1.0 - weights.square().sum()
    cov = (centered.T @ (centered * weights.unsqueeze(1))) / bessel_denom
    return mean, 0.5 * (cov + cov.T), weights


# BEGIN_NGQ_SCALED_NORMS
def _ngq_retry_gap_tilt(tilt: torch.Tensor, gap: torch.Tensor, h: float) -> torch.Tensor:
    """Recover a representable gap²/h after an intermediate square overflows."""
    if h <= 1.0:
        return tilt
    # A row vector is the carried-state M law. A matrix is the uniform T law.
    # Reordering leaves truly unrepresentable values infinite for the caller.
    retry = (gap / h) * gap
    if gap.ndim == 2:
        retry = torch.logsumexp(retry, dim=1) - math.log(gap.shape[1])
    return torch.where(torch.isinf(tilt), retry, tilt)


def _ngq_row_scale(c: torch.Tensor, offset: float = 0.0) -> torch.Tensor:
    """Per-row power of two for extreme FP64 charges. Ordinary rows keep unit scale."""
    peak = c.abs().amax(dim=1).clamp_min(abs(offset))
    exponent = torch.frexp(peak)[1]
    # Leave headroom for the 128-state Gram products and reductions.
    power = torch.where(exponent.abs() > 450, (exponent - 1).clamp_min(-1022), 0)
    return torch.ldexp(torch.ones_like(peak), power)


def _ngq_scaled_norms(c: torch.Tensor, root: torch.Tensor, offset: float,
                      weights: torch.Tensor) -> Tuple[torch.Tensor, float]:
    """Retry the same physical norm including the fixed first feature."""
    scale = _ngq_row_scale(c, offset)
    x, b = c / scale[:, None], offset / scale
    squared = b.square() + 2.0 * b * x.sum(1) + (x @ root).square().sum(1)
    norms = scale * squared.clamp_min(0.0).sqrt()
    return norms, float(torch.sum(weights * norms).item())


def _ngq_scaled_rms(
    norms: torch.Tensor, weights: torch.Tensor,
    # BEGIN_ROOT_WEIGHT_RETRY
    roots: Optional[List[torch.Tensor]] = None,
    # END_ROOT_WEIGHT_RETRY
) -> float:
    weighted = weights.sqrt() * norms
    # BEGIN_ROOT_WEIGHT_RETRY
    if roots:
        weighted = roots[0] * norms
    # END_ROOT_WEIGHT_RETRY
    peak = weighted.abs().amax()
    scale = torch.where(peak > 0, peak, 1.0)
    return float((scale * torch.linalg.norm(weighted / scale)).item())


# END_NGQ_SCALED_NORMS
# === BEGIN_AGENT_NGQ_QUENCHED_MACRO_SLOT ===
@torch.no_grad()
def _ngq_functional_pushforward_step(
    *,
    env_idx: int,
    env_gpu: Dict[str, Any],
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    s_q: torch.Tensor,
    z_q: torch.Tensor,
    alpha_mu: float,
    alpha_pi_e0: float,
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    batch_B: int,
    eta_w: float,
    eta_pi: float,
    eta_y: float,
    eta_f: float,
    eta_mu_track: float,
    gen: torch.Generator,
) -> Tuple[torch.Tensor, torch.Tensor, float, float]:
    device = z_q.device
    Q = z_q.shape[0]
    sig_pi2 = sigma_pi * sigma_pi
    sec_names, _ = active_movable_sectors()
    off_map = {nm: i * S for i, nm in enumerate(sec_names)}
    has_trace = "trace" in (KC_MODE, KA_MODE)
    has_beta = "theta_mu" in off_map
    has_y = "y" in off_map
    has_eta = "eta" in off_map
    has_exact = "exact" in (KC_MODE, KA_MODE)
    reset_prob = float(env_gpu["reset"])

    cw = z_q[:, :S]
    cpi = z_q[:, S : 2 * S]
    cmu = z_q[:, off_map["theta_mu"] : off_map["theta_mu"] + S] if has_beta else None
    cy = z_q[:, off_map["y"] : off_map["y"] + S] if has_y else None
    ceta = z_q[:, off_map["eta"] : off_map["eta"] + S] if has_eta else None
    F_work = torch.ones((Q,), dtype=torch.float64, device=device)

    V_cur = cw @ K_phi
    Mpi_cur = alpha_pi_e0 + (cpi @ K_psi)
    Mmu_cur = alpha_mu * delta_m + (cmu @ K_psi if cmu is not None else 0.0)
    if not isinstance(Mmu_cur, torch.Tensor):
        Mmu_cur = torch.full_like(Mpi_cur, float(Mmu_cur))
    Y_field = (cy @ K_phi) if cy is not None else None
    Feta_field = (1.0 + ceta @ K_psi) if ceta is not None else None
    q_cur, q_cdf_cur, interest_cur = batched_behavior_laws_gpu(
        env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu
    )
    Fexact_field = (
        batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi, M_mu=Mmu_cur, q_override=q_cur)
        if has_exact
        else None
    )

    dC_w = torch.zeros((Q, S), dtype=torch.float64, device=device)
    dC_pi = torch.zeros((Q, S), dtype=torch.float64, device=device)
    dC_y = torch.zeros((Q, S), dtype=torch.float64, device=device) if has_y else None
    dC_eta = torch.zeros((Q, S), dtype=torch.float64, device=device) if has_eta else None

    if SAMPLING_MODE == "T":
        s_work = torch.randint(0, S, (Q,), dtype=torch.int64, device=device, generator=gen)
        if has_trace:
            F_work = gather_state_vec_gpu(interest_cur, s_work).clone()
    else:
        s_work = s_q
        if has_trace:
            F_work = z_q[:, -1].clone()

    for _b in range(batch_B):
        if SAMPLING_MODE == "I":
            u_s = torch.rand((Q,), dtype=torch.float64, device=device, generator=gen)
            s_b = sample_iid_states_gpu(q_cdf_cur, u_s)
        else:
            s_b = s_work

        xi = torch.randn((Q,), dtype=torch.float64, device=device, generator=gen)
        u0 = torch.rand((Q,), dtype=torch.float64, device=device, generator=gen)
        u1 = torch.rand((Q,), dtype=torch.float64, device=device, generator=gen)
        u2 = torch.rand((Q,), dtype=torch.float64, device=device, generator=gen)

        m_pi_s = Mpi_cur.gather(1, s_b.unsqueeze(1)).squeeze(1)
        m_mu_s = Mmu_cur.gather(1, s_b.unsqueeze(1)).squeeze(1)

        if BEHAVIOR_MODE == "B":
            eps_mix = 0.25
            u_mix = torch.rand((Q,), dtype=torch.float64, device=device, generator=gen)
            from_pi = u_mix >= eps_mix
            a = torch.where(from_pi, m_pi_s + sigma_pi * xi, m_mu_s + sigma_mu * xi)
            p_pi = (1.0 / sigma_pi) * torch.exp(-0.5 * ((a - m_pi_s) / sigma_pi) ** 2)
            p_mu0 = (1.0 / sigma_mu) * torch.exp(-0.5 * ((a - m_mu_s) / sigma_mu) ** 2)
            rho = p_pi / torch.clamp((1.0 - eps_mix) * p_pi + eps_mix * p_mu0, min=1e-30)
        else:
            a = m_mu_s + sigma_mu * xi
            u_pi = (m_mu_s - m_pi_s) + sigma_mu * xi if BEHAVIOR_MODE == "D" else a - m_pi_s
            log_rho = math.log(sigma_mu / sigma_pi) + 0.5 * (xi * xi - (u_pi * u_pi) / sig_pi2)
            rho = torch.exp(log_rho)

        u_pi_act = u_pi if BEHAVIOR_MODE == "D" else a - m_pi_s

        if env_idx == 0:
            x_s = env_gpu["states"][s_b]
            slope = torch.where(u1 < torch.special.ndtr(a), torch.full_like(a, 0.8), torch.full_like(a, -0.8))
            ic = 1.0 - slope
            t_val = 2.0 * u2 / (ic + torch.sqrt(ic * ic + 4.0 * slope * u2))
            prop = torch.clamp((t_val * S).to(torch.int64), 0, S - 1)
            sp_b = torch.where(u0 < 0.75, s_b, prop)
            rwd = torch.exp(-0.5 * (a - x_s) ** 2)
        else:
            dir_s = env_gpu["direction"][s_b]
            bias_s = env_gpu["bias"][s_b]
            speed_s = env_gpu["speed"][s_b]
            right = u2 < (0.1 + 0.8 * torch.special.ndtr(dir_s * a + bias_s))
            step_dir = torch.where(u1 < speed_s, torch.where(right, 1, -1), 0)
            reset_sp = torch.clamp((u2 * S).to(torch.int64), 0, S - 1)
            local_sp = torch.clamp(s_b + step_dir, 0, S - 1)
            sp_b = torch.where(u0 < reset_prob, reset_sp, local_sp)
            rwd = env_gpu["rewards"][sp_b]

        v_s = V_cur.gather(1, s_b.unsqueeze(1)).squeeze(1)
        v_sp = V_cur.gather(1, sp_b.unsqueeze(1)).squeeze(1)
        delta = rwd + gamma * v_sp - v_s

        def _mult_q(mode: str) -> torch.Tensor:
            if mode == "unit":
                return torch.ones_like(rho)
            if mode == "fixed":
                return env_gpu["fixed_mult"][s_b]
            if mode == "exact" and Fexact_field is not None:
                return Fexact_field.gather(1, s_b.unsqueeze(1)).squeeze(1)
            if mode == "trace":
                return F_work
            if mode == "learned" and Feta_field is not None:
                return Feta_field.gather(1, s_b.unsqueeze(1)).squeeze(1)
            return torch.ones_like(rho)

        kc_val = _mult_q(KC_MODE)
        ka_val = _mult_q(KA_MODE)

        if SOLVER_MODE == "TD":
            fw = (eta_w / float(batch_B)) * kc_val * rho * delta
            dC_w.scatter_add_(1, s_b.unsqueeze(1), fw.unsqueeze(1))
        elif SOLVER_MODE == "G2" and Y_field is not None and dC_y is not None:
            y_s = Y_field.gather(1, s_b.unsqueeze(1)).squeeze(1)
            fw_s = (eta_w / float(batch_B)) * kc_val * rho * y_s
            dC_w.scatter_add_(1, s_b.unsqueeze(1), fw_s.unsqueeze(1))
            dC_w.scatter_add_(1, sp_b.unsqueeze(1), (-gamma * fw_s).unsqueeze(1))
            fy = (eta_y / float(batch_B)) * kc_val * (rho * delta - y_s)
            dC_y.scatter_add_(1, s_b.unsqueeze(1), fy.unsqueeze(1))
        elif SOLVER_MODE == "TC" and Y_field is not None and dC_y is not None:
            y_s = Y_field.gather(1, s_b.unsqueeze(1)).squeeze(1)
            fw_s = (eta_w / float(batch_B)) * kc_val * rho * delta
            fw_sp = -(eta_w / float(batch_B)) * gamma * kc_val * rho * y_s
            dC_w.scatter_add_(1, s_b.unsqueeze(1), fw_s.unsqueeze(1))
            dC_w.scatter_add_(1, sp_b.unsqueeze(1), fw_sp.unsqueeze(1))
            fy = (eta_y / float(batch_B)) * kc_val * (rho * delta - y_s)
            dC_y.scatter_add_(1, s_b.unsqueeze(1), fy.unsqueeze(1))

        fpi = torch.where(rho == 0, 0.0, (eta_pi / float(batch_B)) * ka_val * rho * delta * (u_pi_act / sig_pi2))
        dC_pi.scatter_add_(1, s_b.unsqueeze(1), fpi.unsqueeze(1))

        if has_eta and Feta_field is not None and dC_eta is not None:
            f_s = Feta_field.gather(1, s_b.unsqueeze(1)).squeeze(1)
            f_sp = Feta_field.gather(1, sp_b.unsqueeze(1)).squeeze(1)
            i_sp = gather_state_vec_gpu(interest_cur, sp_b)
            f_inc = (eta_f / float(batch_B)) * (i_sp + gamma * rho * f_s - f_sp)
            dC_eta.scatter_add_(1, sp_b.unsqueeze(1), f_inc.unsqueeze(1))

        if has_trace:
            F_work = gather_state_vec_gpu(interest_cur, sp_b) + gamma * rho * F_work
        s_work = sp_b

    cw_next = cw + dC_w
    cpi_next = cpi + dC_pi
    alpha_pi_next = alpha_pi_e0
    alpha_mu_next = alpha_mu
    if BEHAVIOR_MODE == "D" and cmu is not None:
        pull_r = eta_pi * 0.05
        cpi_next = cpi_next + pull_r * (cmu - cpi)
        alpha_pi_next = alpha_pi_e0 + pull_r * (alpha_mu * delta_m - alpha_pi_e0)

    blocks_next: List[torch.Tensor] = [cw_next, cpi_next]
    if has_beta and cmu is not None:
        cmu_next = (1.0 - eta_mu_track) * cmu + eta_mu_track * cpi
        alpha_mu_next = (1.0 - eta_mu_track) * alpha_mu + (
            eta_mu_track * alpha_pi_e0 / delta_m if abs(delta_m) > 1e-30 else 0.0
        )
        blocks_next.append(cmu_next)
    if has_y and cy is not None and dC_y is not None:
        blocks_next.append(cy + dC_y)
    if has_eta and ceta is not None and dC_eta is not None:
        blocks_next.append(ceta + dC_eta)
    if has_trace:
        blocks_next.append(F_work.unsqueeze(1))

    z_next = torch.cat(blocks_next, dim=1)
    return s_work, z_next, alpha_mu_next, alpha_pi_next
# === END_AGENT_NGQ_QUENCHED_MACRO_SLOT ===


@torch.no_grad()
def _evolve_quenched_functional_tail(
    *,
    start_step: int,
    L_steps: int,
    batch_B: int,
    R_traj: int,
    Q_particles: int,
    env_gpu: Dict[str, Any],
    K_phi: torch.Tensor,
    K_psi: torch.Tensor,
    rt_phi: torch.Tensor,
    rt_psi: torch.Tensor,
    K_blk: torch.Tensor,
    sec_names: Tuple[str, ...],
    sec_roles: Tuple[str, ...],
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    eta_w: float,
    eta_pi: float,
    eta_y: float,
    eta_f: float,
    eta_mu_track: float,
    theory: Dict[str, Any],
    checkpoint_steps: List[int],
    eval_return_stride: int,
    curve: List[Dict[str, Any]],
    checkpoints: Dict[int, Dict[str, Any]],
    seed: int,
    warm_cbar: Optional[torch.Tensor] = None,
    warm_Vc: Optional[torch.Tensor] = None,
    warm_alpha_mu: float = 1.0,
    warm_alpha_pi_e0: float = 0.0,
) -> Dict[str, Any]:
    device = K_phi.device
    has_trace = "trace" in (KC_MODE, KA_MODE)
    has_exact = "exact" in (KC_MODE, KA_MODE)
    off_map = {nm: i * S for i, nm in enumerate(sec_names)}
    has_beta = "theta_mu" in off_map
    has_y = "y" in off_map
    has_eta = "eta" in off_map
    D_charge = len(sec_names) * S

    quad_gen = torch.Generator(device=device).manual_seed(int(seed) + 918273 + env_gpu["env_idx"] * 7919)

    Q = max(int(Q_particles), 25600) if device.type == "cuda" else int(Q_particles)
    diagnostics = {"Q_particles": Q, "split_unstable_t": None,
                   "gaussian_reference_pole_t": None, "numerical_overflow_t": None}
    rt_blk = torch.block_diag(*[rt_phi if r == "phi" else rt_psi for r in sec_roles])
    D_z = D_charge + (1 if has_trace else 0)
    # A partial final cycle must not privilege the first states. With a full
    # number of cycles no extra draw is needed and the original stream is unchanged.
    offset = torch.randint(S, (), device=device, generator=quad_gen) if Q % S else 0
    s_q = ((torch.arange(Q, dtype=torch.int64, device=device) + offset) % S).contiguous()
    z_q = torch.zeros((Q, D_z), dtype=torch.float64, device=device)
    alpha_mu = float(warm_alpha_mu)
    alpha_pi_e0 = float(warm_alpha_pi_e0)

    if warm_cbar is not None and warm_Vc is not None:
        ev, vec = torch.linalg.eigh(0.5 * (warm_Vc + warm_Vc.T))
        fac = vec * ev.clamp_min(0.0).sqrt()
        eps_z = torch.randn((Q, D_charge), dtype=torch.float64, device=device, generator=quad_gen)
        z_q[:, :D_charge] = warm_cbar.to(device).unsqueeze(0) + eps_z @ fac.T
    if has_trace:
        z_q[:, -1] = env_gpu["interest"][s_q]

    if warm_cbar is not None:
        s_q, z_q, alpha_mu, alpha_pi_e0 = _ngq_functional_pushforward_step(
            env_idx=env_gpu["env_idx"],
            env_gpu=env_gpu,
            K_phi=K_phi,
            K_psi=K_psi,
            s_q=s_q,
            z_q=z_q,
            alpha_mu=alpha_mu,
            alpha_pi_e0=alpha_pi_e0,
            gamma=gamma,
            delta_m=delta_m,
            sigma_pi=sigma_pi,
            sigma_mu=sigma_mu,
            batch_B=batch_B,
            eta_w=eta_w,
            eta_pi=eta_pi,
            eta_y=eta_y,
            eta_f=eta_f,
            eta_mu_track=eta_mu_track,
            gen=quad_gen,
        )
        loop_start = start_step + 1
    else:
        loop_start = start_step

    last_ret = last_ret_mu = None

    for n in range(loop_start, L_steps + 1):
        t_trans = n * batch_B
        if not _is_tensor_healthy(z_q):
            diagnostics["numerical_overflow_t"] = t_trans
            break

        mac_split_pct = None
        # This is an unweighted stability diagnostic on the raw Q-particle
        # population. The Step 11 estimate below has its own integration weights.
        if n > 0 and Q >= 16:
            half_r = Q // 2
            c_sub = z_q[:, :D_charge]
            c0_s, c1_s = c_sub[:half_r], c_sub[half_r : 2 * half_r]
            d0_s = c0_s - c0_s.mean(dim=0, keepdim=True)
            d1_s = c1_s - c1_s.mean(dim=0, keepdim=True)
            full_ds = c_sub - c_sub.mean(dim=0, keepdim=True)
            # BEGIN_NGQ_SCALED_NORMS
            # The ratio uses one common scale for both halves and the full
            # covariance. The unnormalized products can overflow before /Q.
            # Scale the fluctuations. A common offset cancels when centering.
            split_scale = _ngq_row_scale(full_ds).amax()
            d0_s.div_(split_scale)
            d1_s.div_(split_scale)
            # END_NGQ_SCALED_NORMS
            cov0_s = (d0_s.T @ d0_s) / float(max(half_r - 1, 1))
            cov1_s = (d1_s.T @ d1_s) / float(max(half_r - 1, 1))
            diff_phys = rt_blk @ (cov0_s - cov1_s) @ rt_blk
            # BEGIN_NGQ_SCALED_NORMS
            full_ds.div_(split_scale)
            # END_NGQ_SCALED_NORMS
            full_phys = rt_blk @ ((full_ds.T @ full_ds) / float(Q - 1)) @ rt_blk
            scale = torch.maximum(diff_phys.abs().max(), full_phys.abs().max())
            if not bool(torch.isfinite(scale)):
                diagnostics["numerical_overflow_t"] = t_trans
                break
            if bool(scale > 0.0):
                denom_f = torch.linalg.norm(full_phys / scale)
                if bool(denom_f > 0.0):
                    mac_split_pct = float((50.0 * torch.linalg.norm(diff_phys / scale) / denom_f).item())

        # BEGIN_NGQ_SCALED_NORMS
        roots = []
        # END_NGQ_SCALED_NORMS
        mean_z, cov_z, w_q = _cramer_quenched_functional_moments(
            z_q, R_traj, has_trace, K_phi,
            # BEGIN_NGQ_SCALED_NORMS
            roots,
            # END_NGQ_SCALED_NORMS
        )
        if not (_is_tensor_healthy(mean_z) and _is_tensor_healthy(cov_z)):
            diagnostics["numerical_overflow_t"] = t_trans
            break

        cw_q = z_q[:, :S]
        cpi_q = z_q[:, S : 2 * S]
        w_norms = (cw_q @ rt_phi).square().sum(dim=1).clamp_min(0.0).sqrt()
        pi_norms = (alpha_pi_e0 ** 2 + 2.0 * alpha_pi_e0 * cpi_q.sum(dim=1) + (cpi_q @ rt_psi).square().sum(dim=1)).clamp_min(0.0).sqrt()
        w_norm = float(torch.sum(w_q * w_norms).item())
        th_norm = float(torch.sum(w_q * pi_norms).item())
        # BEGIN_NGQ_SCALED_NORMS
        # These scalar summaries have already been transferred to the host.
        # Retry failed reductions only, without extra normal-path synchronization.
        if not math.isfinite(w_norm):
            w_norms, w_norm = _ngq_scaled_norms(cw_q, rt_phi, 0.0, w_q)
        if not math.isfinite(th_norm):
            pi_norms, th_norm = _ngq_scaled_norms(cpi_q, rt_psi, alpha_pi_e0, w_q)
        # END_NGQ_SCALED_NORMS

        if BEHAVIOR_MODE == "B":
            c_mix = 0.75 * cpi_q
            b0_mix = 0.75 * alpha_pi_e0 + 0.25 * delta_m
            mu_norms = (b0_mix ** 2 + 2.0 * b0_mix * c_mix.sum(dim=1) + (c_mix @ rt_psi).square().sum(dim=1)).clamp_min(0.0).sqrt()
            mu_norm = float(torch.sum(w_q * mu_norms).item())
            # BEGIN_NGQ_SCALED_NORMS
            if not math.isfinite(mu_norm):
                _, mu_norm = _ngq_scaled_norms(c_mix, rt_psi, b0_mix, w_q)
            # END_NGQ_SCALED_NORMS
        elif has_beta:
            o_m = off_map["theta_mu"]
            cmu_q = z_q[:, o_m : o_m + S]
            b0_cur = alpha_mu * delta_m
            mu_norms = (b0_cur ** 2 + 2.0 * b0_cur * cmu_q.sum(dim=1) + (cmu_q @ rt_psi).square().sum(dim=1)).clamp_min(0.0).sqrt()
            mu_norm = float(torch.sum(w_q * mu_norms).item())
            # BEGIN_NGQ_SCALED_NORMS
            if not math.isfinite(mu_norm):
                _, mu_norm = _ngq_scaled_norms(cmu_q, rt_psi, b0_cur, w_q)
            # END_NGQ_SCALED_NORMS
        else:
            mu_norm = abs(float(delta_m))

        cbar_d = mean_z[:D_charge]
        Vc_d = cov_z[:D_charge, :D_charge]
        # Bessel correction belongs to covariance only, never to a raw second moment.
        w_rms = float((w_q @ w_norms.square()).sqrt().item())
        th_rms = float((w_q @ pi_norms.square()).sqrt().item())
        # BEGIN_NGQ_SCALED_NORMS
        if roots or not math.isfinite(w_rms) or (w_rms == 0.0 and w_norm > 0.0):
            w_rms = _ngq_scaled_rms(w_norms, w_q, roots)
        if roots or not math.isfinite(th_rms) or (th_rms == 0.0 and th_norm > 0.0):
            th_rms = _ngq_scaled_rms(pi_norms, w_q, roots)
        # END_NGQ_SCALED_NORMS

        var_field = torch.sum((K_psi @ Vc_d[S : 2 * S, S : 2 * S]) * K_psi, dim=1).clamp_min(0.0)
        max_vs = float(var_field.max().item())

        if BEHAVIOR_MODE in ("T", "D"):
            var_field = torch.sum((K_psi @ _gap_covariance(Vc_d)) * K_psi, dim=1).clamp_min(0.0)
        max_gap_var = float(var_field.max().item())
        track_m2 = BEHAVIOR_MODE != "B" and has_trace
        if track_m2:
            # One-step multiplier moment for the next batch's first action.
            # M carries each particle's terminal state. T resets independently
            # to uniform p0. Step 11 weights affect only this observation.
            d2_val = theory["D_2"]
            if d2_val <= 0.0:
                tracked_log_m2 = None  # intrinsic pole at t=0
            else:
                gap = alpha_pi_e0 - alpha_mu * delta_m + ((cpi_q - cmu_q) if has_beta else cpi_q) @ K_psi
                log_m2 = 2.0 * math.log(gamma * sigma_mu) - math.log(sigma_pi) - 0.5 * math.log(d2_val)
                if SAMPLING_MODE == "M":
                    tilt = gather_state_vec_gpu(gap, s_q).square() / d2_val
                else:  # All remaining trace configurations use T.
                    tilt = torch.logsumexp(gap.square() / d2_val, dim=1) - math.log(S)
                # BEGIN_NGQ_SCALED_NORMS
                if d2_val > 1.0:
                    active_gap = gather_state_vec_gpu(gap, s_q) if SAMPLING_MODE == "M" else gap
                    tilt = _ngq_retry_gap_tilt(tilt, active_gap, d2_val)
                # END_NGQ_SCALED_NORMS
                terms = torch.where(w_q > 0, w_q.log() + tilt, -torch.inf)
                # BEGIN_NGQ_SCALED_NORMS
                if roots:
                    terms = torch.where(roots[0] > 0, 2.0 * roots[0].log() + tilt, -torch.inf)
                # END_NGQ_SCALED_NORMS
                tracked_log_m2 = log_m2 + float(torch.logsumexp(terms, dim=0).item())

        return_evaluated = n in (0, 1, L_steps) or n % eval_return_stride == 0
        if return_evaluated:
            m_pi = alpha_pi_e0 + cpi_q @ K_psi
            last_ret = evaluate_policy_returns_macro_torch(env_gpu, m_pi, sigma_pi, weights=w_q)
            if BEHAVIOR_MODE == "B":
                last_ret_mu = evaluate_policy_returns_macro_torch(env_gpu, m_pi, sigma_pi, weights=w_q, mixture=True)
            elif has_beta:
                m_mu = alpha_mu * delta_m + cmu_q @ K_psi
                last_ret_mu = evaluate_policy_returns_macro_torch(env_gpu, m_mu, sigma_mu, weights=w_q)
            elif last_ret_mu is None:
                last_ret_mu = evaluate_policy_returns_macro_torch(env_gpu, torch.full_like(m_pi[:1], delta_m), sigma_mu)

        pt: Dict[str, Any] = {
            "n": n,
            "t": t_trans,
            "w_norm": w_norm,
            "w_rms": w_rms,
            "theta_norm": th_norm,
            "theta_rms": th_rms,
            "mu_norm": mu_norm,
            "return_evaluated": return_evaluated,
            "return_pi": last_ret if return_evaluated else None,
            "return_mu": last_ret_mu if return_evaluated else None,
            "max_vs": max_vs,
            "max_gap_var": max_gap_var,
            "particle_half_split_cov_discrepancy_pct": mac_split_pct,
        }
        if track_m2:
            # Use the actual statewise gap at step n for the trace boundary.
            pt["tracked_log_m2"] = tracked_log_m2
        if has_y:
            o_y = off_map["y"]
            cy_q = z_q[:, o_y : o_y + S]
            y_norms = (cy_q @ rt_phi).square().sum(dim=1).clamp_min(0.0).sqrt()
            pt["y_norm"] = float(torch.sum(w_q * y_norms).item())
            # BEGIN_NGQ_SCALED_NORMS
            if not math.isfinite(pt["y_norm"]):
                _, pt["y_norm"] = _ngq_scaled_norms(cy_q, rt_phi, 0.0, w_q)
            # END_NGQ_SCALED_NORMS
        if has_eta:
            o_e = off_map["eta"]
            ceta_q = z_q[:, o_e : o_e + S]
            eta_norms = (1.0 + 2.0 * ceta_q.sum(dim=1) + (ceta_q @ rt_psi).square().sum(dim=1)).clamp_min(0.0).sqrt()
            pt["eta_norm"] = float(torch.sum(w_q * eta_norms).item())
            # BEGIN_NGQ_SCALED_NORMS
            if not math.isfinite(pt["eta_norm"]):
                _, pt["eta_norm"] = _ngq_scaled_norms(ceta_q, rt_psi, 1.0, w_q)
            # END_NGQ_SCALED_NORMS
        if has_exact:
            f_exact = batched_exact_occupancy_gpu(
                env_gpu, alpha_pi_e0 + cpi_q @ K_psi, gamma, sigma_pi,
                M_mu=alpha_mu * delta_m + cmu_q @ K_psi if has_beta else None,
            )
            pt["exact_norm"] = float((w_q @ torch.linalg.norm(f_exact, dim=1)).item())
        if has_trace:
            f_q = z_q[:, -1]
            pt["trace_norm"] = float(torch.sum(w_q * f_q.abs()).item())
            pt["trace_rms"] = float((w_q @ f_q.square()).sqrt().item())
            # BEGIN_NGQ_SCALED_NORMS
            if SAMPLING_MODE != 'T' and (roots or not math.isfinite(pt["trace_rms"])):
                pt["trace_rms"] = _ngq_scaled_rms(f_q, w_q, roots)
            # END_NGQ_SCALED_NORMS
        if any(isinstance(x, float) and not math.isfinite(x) for x in pt.values()):
            diagnostics["numerical_overflow_t"] = t_trans
            break

        if n in checkpoint_steps:
            ubar_d = K_blk @ cbar_d
            Vu_d = K_blk @ Vc_d @ K_blk
            if not (_is_tensor_healthy(ubar_d) and _is_tensor_healthy(Vu_d)):
                diagnostics["numerical_overflow_t"] = t_trans
                break
            checkpoints[n] = {
                "cbar": cbar_d.detach().cpu().clone(),
                "Vc": Vc_d.detach().cpu().clone(),
                "ubar": ubar_d.detach().cpu().clone(),
                "Vu": Vu_d.detach().cpu().clone(),
                "sector_names": sec_names,
                "sector_gram_roles": sec_roles,
            }
            if BEHAVIOR_MODE in ("T", "D"):
                checkpoints[n].update(alpha_pi_e0=float(alpha_pi_e0), alpha_mu=float(alpha_mu))

        curve.append(pt)
        if mac_split_pct is not None and mac_split_pct > 50.0 and diagnostics["split_unstable_t"] is None:
            diagnostics["split_unstable_t"] = t_trans
        if track_m2 and d2_val > 0.0 and diagnostics["gaussian_reference_pole_t"] is None and 2 * max_gap_var >= d2_val:
            diagnostics["gaussian_reference_pole_t"] = t_trans
        if n < L_steps:
            s_q, z_q, alpha_mu, alpha_pi_e0 = _ngq_functional_pushforward_step(
                env_idx=env_gpu["env_idx"],
                env_gpu=env_gpu,
                K_phi=K_phi,
                K_psi=K_psi,
                s_q=s_q,
                z_q=z_q,
                alpha_mu=alpha_mu,
                alpha_pi_e0=alpha_pi_e0,
                gamma=gamma,
                delta_m=delta_m,
                sigma_pi=sigma_pi,
                sigma_mu=sigma_mu,
                batch_B=batch_B,
                eta_w=eta_w,
                eta_pi=eta_pi,
                eta_y=eta_y,
                eta_f=eta_f,
                eta_mu_track=eta_mu_track,
                gen=quad_gen,
            )
    return diagnostics


@torch.no_grad()
def run_macro_dmft_condition(
    *,
    env_name: str,
    feat_kind: str,
    N_dim: int,
    R_traj: int,
    T_horizon: int,
    batch_B: int,
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    eta_w: float,
    eta_pi: float,
    eta_y: float = 0.15,
    eta_f: float = 0.08,
    eta_mu_track: float = 0.10,
    Q_particles: int = 4096,
    seed: int = 20269999,
    table_seed: int = 0,
    macro_kernel_mode: str = "matched_gram",
    device_str: str = "cuda",
) -> Dict[str, Any]:
    t0 = time.monotonic()
    use_cuda = (device_str.startswith("cuda") and torch.cuda.is_available())
    device = torch.device("cuda:0" if use_cuda else "cpu")

    env_gpu = build_env_model(env_name, gamma, delta_m, sigma_pi, sigma_mu, device)
    if macro_kernel_mode == "infinite_width_limit":
        K_phi = build_asymptotic_limiting_gram(feat_kind, "phi", device=device)
        K_psi = build_asymptotic_limiting_gram(feat_kind, "psi", device=device)
    else:
        Phi_t = build_highdim_feature_table(feat_kind, "phi", N_dim, table_seed=table_seed, device=device)
        Psi_t = build_highdim_feature_table(feat_kind, "psi", N_dim, table_seed=table_seed, device=device)
        K_phi = (Phi_t @ Phi_t.T).contiguous()
        K_psi = (Psi_t @ Psi_t.T).contiguous()

    rt_phi, rank_phi = _root_symmetric(K_phi)
    rt_psi, rank_psi = _root_symmetric(K_psi)
    sec_names, sec_roles = active_movable_sectors()
    sec_grams = [K_phi if r == "phi" else K_psi for r in sec_roles]
    K_blk = torch.block_diag(*sec_grams)

    theory = compute_theoretical_c2_and_tmax(gamma, delta_m, sigma_pi, sigma_mu, R_traj)
    L_steps = max(1, int(T_horizon) // int(batch_B))
    checkpoint_steps = sorted(list({0, 1, max(1, L_steps // 4), max(1, L_steps // 2), max(1, (3 * L_steps) // 4), L_steps}))
    eval_return_stride = max(1, L_steps // 20)

    has_trace = "trace" in (KC_MODE, KA_MODE)
    innate_pole = bool(theory.get("innate_gauss_pole", False))
    use_closed_gaussian = (DMFT_ROUTE == "GAUSSIAN_10_STEP") and (not has_trace)

    curve: List[Dict[str, Any]] = []
    checkpoints: Dict[int, Dict[str, Any]] = {}
    macro_pole_cross_t: Optional[int] = 0 if innate_pole else None
    diagnostics = {"Q_particles": None, "split_unstable_t": None,
                   "gaussian_reference_pole_t": None, "numerical_overflow_t": None}
    state_nodes = return_nodes = norm_nodes = None

    if use_closed_gaussian:
        solver = ClosedGaussianMacroDMFT(
            env_gpu=env_gpu,
            K_phi=K_phi,
            K_psi=K_psi,
            gamma=gamma,
            delta_m=delta_m,
            sigma_pi=sigma_pi,
            sigma_mu=sigma_mu,
            eta_w=eta_w,
            eta_pi=eta_pi,
            batch_B=batch_B,
            eta_y=eta_y,
            eta_f=eta_f,
            eta_mu_track=eta_mu_track,
            Q_particles=Q_particles,
            seed_offset=int(seed) % 100000,
        )
        tracked_markov = (SAMPLING_MODE == "M" and BEHAVIOR_MODE == "D" and
                          SOLVER_MODE == "TD" and OBJECTIVE_MODE == "J")
        if tracked_markov:
            solver.markov_psd_audit = {
                key: {"batches": 0, "component_count": 0, "raw_min_eigenvalue": 0.0,
                      "worst_component": None, "worst_total": None}
                for key in ("before_refinement", "applied")
            }
            solver.markov_psd_audit["nodes_after_refinement"] = (
                2 * len(solver.env["_single_edge_nodes"]) if solver.B == 1 else 4 * MARKOV_NODES_PER_STATE
            )
            diagnostics["markov_psd_audit"] = solver.markov_psd_audit
        # Counts are per non-degenerate Gaussian component. Exact ratios
        # require joint policy fields, which can use a larger quadrature.
        if solver.is_markov:
            state_nodes = (len(solver.env["_rollout_nodes"]) if "_rollout_nodes" in solver.env
                           else len(solver.env["_single_edge_nodes"]) if "_single_edge_nodes" in solver.env
                           else MARKOV_NODES_PER_STATE)
            return_nodes = len(solver.Z_ret_eval)
            norm_nodes = len(solver.Z_norm_eval)
            if solver.has_beta and solver.has_exact:
                return_nodes = max(return_nodes, len(solver.Z_state))
            # BEGIN_TRACKED_ROLLOUT_OBSERVATION
            if "_rollout_nodes" in solver.env and BEHAVIOR_MODE == "D":
                norm_nodes = return_nodes = state_nodes
            # END_TRACKED_ROLLOUT_OBSERVATION
        else:
            state_nodes = 4 * solver.D + 64 if BEHAVIOR_MODE == "B" and not solver.use_two_phase else len(solver.Z_nodes)
            return_nodes = len(solver.Z_nodes) if solver.has_beta and solver.has_exact else len(solver.Z_ret_iid)
            norm_nodes = len(solver.Z_norm_iid)
        last_ret = last_ret_mu = None

        for n in range(L_steps + 1):
            t_trans = n * batch_B
            stats, w_ret, m_ret, m_mu_ret = solver.predict_observables()

            return_evaluated = n in (0, 1, L_steps) or n % eval_return_stride == 0
            if return_evaluated:
                last_ret = evaluate_policy_returns_macro_torch(env_gpu, m_ret, sigma_pi, weights=w_ret)
                if BEHAVIOR_MODE == "B":
                    last_ret_mu = evaluate_policy_returns_macro_torch(env_gpu, m_ret, sigma_pi, weights=w_ret, mixture=True)
                elif BEHAVIOR_MODE in ("T", "D"):
                    last_ret_mu = evaluate_policy_returns_macro_torch(env_gpu, m_mu_ret, sigma_mu, weights=w_ret)
                elif n == 0:
                    last_ret_mu = evaluate_policy_returns_macro_torch(env_gpu, m_mu_ret, sigma_mu)

            pt_row: Dict[str, Any] = {
                "n": n,
                "t": t_trans,
                "w_norm": stats["w_norm"],
                "w_rms": stats["w_rms"],
                "theta_norm": stats["theta_norm"],
                "theta_rms": stats["theta_rms"],
                "mu_norm": stats["mu_norm"],
                "return_evaluated": return_evaluated,
                "return_pi": last_ret if return_evaluated else None,
                "return_mu": last_ret_mu if return_evaluated else None,
                "max_vs": solver.max_vs,
                "max_gap_var": solver.max_gap_var,
                "max_cond_gap_var": solver.max_cond_vs,
            }
            for extra_k in ("y_norm", "y_rms", "eta_norm", "eta_rms", "exact_norm"):
                if extra_k in stats:
                    pt_row[extra_k] = stats[extra_k]
            if any(isinstance(x, float) and not math.isfinite(x) for x in pt_row.values()):
                diagnostics["numerical_overflow_t"] = t_trans
                break

            if n in checkpoint_steps:
                ubar_d = K_blk @ solver.cbar
                Vu_d = K_blk @ solver.Vc @ K_blk
                if not (_is_tensor_healthy(ubar_d) and _is_tensor_healthy(Vu_d)):
                    diagnostics["numerical_overflow_t"] = t_trans
                    break
                checkpoints[n] = {
                    "cbar": solver.cbar.detach().cpu().clone(),
                    "Vc": solver.Vc.detach().cpu().clone(),
                    "ubar": ubar_d.detach().cpu().clone(),
                    "Vu": Vu_d.detach().cpu().clone(),
                    "sector_names": sec_names,
                    "sector_gram_roles": sec_roles,
                }
                if BEHAVIOR_MODE in ("T", "D"):
                    checkpoints[n].update(alpha_pi_e0=float(solver.alpha_pi_e0), alpha_mu=float(solver.alpha_mu))

            curve.append(pt_row)
            if BEHAVIOR_MODE != "B" and macro_pole_cross_t is None and solver.max_cond_vs >= solver.v_crit:
                macro_pole_cross_t = t_trans
            if macro_pole_cross_t is not None:
                break
            if n < L_steps:
                try:
                    ok = _advance_tracked_markov(solver) if tracked_markov else solver.step()
                except FloatingPointError:
                    ok = False
                if not ok:
                    diagnostics["numerical_overflow_t"] = (n + 1) * batch_B
                    break
    else:
        diagnostics = _evolve_quenched_functional_tail(
            start_step=0,
            L_steps=L_steps,
            batch_B=batch_B,
            R_traj=R_traj,
            Q_particles=Q_particles,
            env_gpu=env_gpu,
            K_phi=K_phi,
            K_psi=K_psi,
            rt_phi=rt_phi,
            rt_psi=rt_psi,
            K_blk=K_blk,
            sec_names=sec_names,
            sec_roles=sec_roles,
            gamma=gamma,
            delta_m=delta_m,
            sigma_pi=sigma_pi,
            sigma_mu=sigma_mu,
            eta_w=eta_w,
            eta_pi=eta_pi,
            eta_y=eta_y,
            eta_f=eta_f,
            eta_mu_track=eta_mu_track,
            theory=theory,
            checkpoint_steps=checkpoint_steps,
            eval_return_stride=eval_return_stride,
            curve=curve,
            checkpoints=checkpoints,
            seed=seed,
        )

    if use_closed_gaussian:
        backend_label = "CLOSED_GAUSSIAN_10_STEP"
    else:
        backend_label = "QUENCHED_CRAMER_FUNCTIONAL_NGQ_11_STEP"

    return {
        "config_id": CONFIG_ID,
        "dmft_route": DMFT_ROUTE,
        "active_movable_sectors": list(sec_names),
        "sector_gram_roles": list(sec_roles),
        "solver_backend": backend_label,
        "macro_kernel_mode": macro_kernel_mode,
        "effective_gram_rank_phi": rank_phi,
        "effective_gram_rank_psi": rank_psi,
        "env": env_name,
        "feature": feat_kind,
        "N_dim": N_dim,
        "R_traj": R_traj,
        "return_protocol": "J1000_uniform_gamma_0.995",
        "Q_particles_requested": Q_particles,
        "gaussian_state_nodes": state_nodes,
        "gaussian_return_nodes": return_nodes,
        "gaussian_norm_nodes": norm_nodes,
        **diagnostics,
        "T_horizon": T_horizon,
        "batch_B": batch_B,
        "curve": curve,
        "checkpoints": checkpoints,
        "K_phi": K_phi.detach().cpu(),
        "K_psi": K_psi.detach().cpu(),
        "theory_c2": theory,
        "theoretical_T_max": theory["theoretical_T_max"],
        "macro_pole_cross_t": macro_pole_cross_t,
        "post_pole_quenched_continuation": False,
        "elapsed_sec": round(time.monotonic() - t0, 4),
    }
