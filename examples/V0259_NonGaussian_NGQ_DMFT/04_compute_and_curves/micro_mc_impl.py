#!/usr/bin/env python3
r"""
Locked 10,000-Trajectory High-Dimensional Microscopic Monte Carlo Skeleton (`micro_mc_impl.py`).

Supports all 1,584 linear-V Deadly-Triad RL configurations (V0001-V1584) in PyTorch FP64 with optional Triton return evaluation
(CUDA GPU & CPU) across arbitrary feature widths N >= 3, bidirectional behavior-target variance
ratios, dynamic per-iteration `exact` occupancy ratios `f_n^*(s) = d_{\pi_n,\gamma}(s) / q_\mu(s)`,
and full active multi-sector (`w, theta_pi, [theta_mu], [y], [eta]`) parameter covariance checkpoints.
Strictly isolated from `macro_dmft_impl.py`: computes ONLY microscopic trajectory ensembles.
"""
from __future__ import annotations

import math
import time
from typing import Any, Dict, List, Optional, Tuple

import torch

S = 128
RESET = 0.005
INV_SQRT2 = 0.70710678118654752440
FEATURE_MASTER_SEED = 20261119
ENV_NAMES = ("E1", "E2", "E3+", "E3-")
FEAT_KINDS = ("G", "K", "H", "S")
STATES_CPU = -1.0 + (2.0 * torch.arange(S, dtype=torch.float64) + 1.0) / float(S)
U_PLUS_CPU = (1.0 + 0.8 * STATES_CPU) / float(S)
U_MINUS_CPU = (1.0 - 0.8 * STATES_CPU) / float(S)
RETURN_DISCOUNT = 0.995
RETURN_HORIZON = 1000

# === BEGIN_CONFIG_SPEC_CONSTANTS ===
CONFIG_ID = "V0259"
OBJECTIVE_MODE = "J"    # "J" or "B"
SOLVER_MODE = "TD"          # "TD", "G2", "TC"
BEHAVIOR_MODE = "D"      # "A", "B", "T", "D"
SAMPLING_MODE = "T"      # "I", "M", "T"
KC_MODE = "trace"                  # "unit", "fixed", "exact", "trace", "learned"
KA_MODE = "learned"                  # "unit", "fixed", "exact", "trace", "learned"
# === END_CONFIG_SPEC_CONSTANTS ===


def active_movable_sectors() -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    """
    Returns `(sector_names, sector_gram_roles)` for all non-frozen parameter sectors
    participating in the full multi-sector parameter dynamics & noise covariance matrix.
    """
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


def build_highdim_feature_table(
    kind: str, role: str, N_dim: int, table_seed: int = 0, device: Optional[torch.device] = None
) -> torch.Tensor:
    """Deterministic (S x N_dim) FP64 feature matrix supporting any N_dim >= 3."""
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
    if OBJECTIVE_MODE == "B":
        # Match train_kernels.cu: z.interest[j] = obj_b ? .005 : .005/(NS*z.q[j]) = (1 - gamma)
        interest = torch.full((S,), 1.0 - gamma, dtype=torch.float64)
    exact_mult0 = d_pi0 / q
    fixed_mult = 1.0 + 0.5 * STATES_CPU

    return {
        "env_idx": env_idx,
        "env_name": env_name,
        "reset": RESET,
        "gamma": float(gamma),
        "delta_m": float(delta_m),
        "sigma_pi": float(sigma_pi),
        "sigma_mu": float(sigma_mu),
        "states": STATES_CPU.to(device),
        "u_plus": U_PLUS_CPU.to(device),
        "u_minus": U_MINUS_CPU.to(device),
        "speed": speed.to(device),
        "direction": direction.to(device),
        "bias": bias.to(device),
        "rewards": rewards.to(device),
        "P0": P0.to(device),
        "P_diff": P_diff.to(device),
        "P_mu": P_mu.to(device),
        "q": q.to(device),
        "q_cdf": q_cdf.to(device),
        "interest": interest.to(device),
        "exact_mult": exact_mult0.to(device),
        "fixed_mult": fixed_mult.to(device),
        "mask_r": torch.tensor([[1.0] * (S - 1) + [0.0]], dtype=torch.float64, device=device),
        "mask_l": torch.tensor([[0.0] + [1.0] * (S - 1)], dtype=torch.float64, device=device),
    }


@torch.no_grad()
def batched_behavior_laws_gpu(
    env_gpu: Dict[str, Any],
    Mpi_cur: torch.Tensor,
    Mmu_cur: Optional[torch.Tensor],
    gamma: float,
    sigma_pi: float,
    sigma_mu: float,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    r"""
    Exact per-trajectory dynamic behavior stationary distribution `q_{\mu_n}(s)`,
    cumulative distribution `q_cdf_n(s)`, and emphatic interest `i_n(s)` matching
    `train_kernels.cu:161-168` & `model_state_law(..., gamma=1.0)` in `model.cuh:86-154`:
      - Behavior `A`: frozen `q_{\mu_0}` (`O(1)` return of precomputed 1D tensors).
      - Behavior `B`: dynamic mixture gate `0.75 * gate(\pi_n) + 0.25 * gate(\mu_0)`.
      - Behavior `T`/`D`: dynamic tracked behavior gate `gate(\mu_n)`.
    """
    if BEHAVIOR_MODE == "A":
        return env_gpu["q"], env_gpu["q_cdf"], env_gpu["interest"]

    squeeze = Mpi_cur.ndim == 1
    if squeeze:
        Mpi_cur = Mpi_cur.unsqueeze(0)
    R_cnt = Mpi_cur.shape[0]
    device = Mpi_cur.device
    env_idx = int(env_gpu["env_idx"])
    reset_p = float(env_gpu["reset"])
    inv_den_pi = 1.0 / math.sqrt(1.0 + sigma_pi * sigma_pi)
    inv_den_mu = 1.0 / math.sqrt(1.0 + sigma_mu * sigma_mu)

    if Mmu_cur is None:
        mmu_mat = torch.full_like(Mpi_cur, float(env_gpu["delta_m"]))
    elif Mmu_cur.ndim == 1:
        mmu_mat = Mmu_cur.unsqueeze(0).expand(R_cnt, S)
    else:
        mmu_mat = Mmu_cur

    if env_idx == 0:
        gate_t = torch.special.ndtr(Mpi_cur * inv_den_pi)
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
        gate_t = torch.special.ndtr((dir_t * Mpi_cur + bias_t) * inv_den_pi)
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
    """Match train_kernels.cu: take the first state with u strictly below its cumulative mass."""
    if q_cdf.ndim == 1:
        return torch.searchsorted(q_cdf, u_s, right=True).clamp_(0, S - 1)
    return torch.searchsorted(q_cdf.contiguous(), u_s.unsqueeze(1).contiguous(), right=True).squeeze(1).clamp_(0, S - 1)


def gather_state_vec_gpu(vec: torch.Tensor, s_idx: torch.Tensor) -> torch.Tensor:
    """Gathers per-trajectory state values from either 1D `(S,)` or 2D `(R_cnt, S)` `vec`."""
    if vec.ndim == 1:
        return vec[s_idx]
    return vec.gather(1, s_idx.unsqueeze(1)).squeeze(1)


@torch.no_grad()
def batched_exact_occupancy_gpu(
    env_gpu: Dict[str, Any],
    Mpi_cur: torch.Tensor,
    gamma: float,
    sigma_pi: float,
    Mmu_cur: Optional[torch.Tensor] = None,
    q_override: Optional[torch.Tensor] = None,
) -> torch.Tensor:
    r"""
    Exact parallel GPU analytical occupancy ratio `f_n^*(s) = d_{\pi_n,\gamma}(s) / q_{\mu_n}(s)`
    matching `model_occupancy` in `src/core/model.cuh` & `train_kernels.cu` across R_traj trajectories:
      - E1 (`env_idx == 0`): closed-form rank-1 Sherman-Morrison resolvent.
      - E2, E3+, E3- (`env_idx != 0`): exact 7-step parallel cyclic reduction tridiagonal solver
        with `reset = env_gpu["reset"]` (`RESET = 0.005`).
    """
    squeeze = Mpi_cur.ndim == 1
    if squeeze:
        Mpi_cur = Mpi_cur.unsqueeze(0)
    R_cnt = Mpi_cur.shape[0]
    device = Mpi_cur.device
    env_idx = int(env_gpu["env_idx"])
    reset_p = float(env_gpu["reset"])
    inv_den = 1.0 / math.sqrt(1.0 + sigma_pi * sigma_pi)

    if q_override is not None:
        q_mat = q_override.unsqueeze(0).expand(R_cnt, S) if q_override.ndim == 1 else q_override
    elif BEHAVIOR_MODE != "A":
        q_dyn, _, _ = batched_behavior_laws_gpu(
            env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, float(env_gpu["sigma_mu"])
        )
        q_mat = q_dyn.unsqueeze(0).expand(R_cnt, S) if q_dyn.ndim == 1 else q_dyn
    else:
        q_mat = env_gpu["q"].unsqueeze(0).expand(R_cnt, S)

    if OBJECTIVE_MODE == "J":
        start_mat = torch.full((R_cnt, S), 1.0 / float(S), dtype=torch.float64, device=device)
    else:
        start_mat = q_mat

    if env_idx == 0:
        gate = torch.special.ndtr(Mpi_cur * inv_den)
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
        gate = torch.special.ndtr((dir_t * Mpi_cur + bias_t) * inv_den)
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


def _policy_values_gpu(
    env_gpu: Dict[str, Any],
    env_idx: int,
    m_pi_batch: torch.Tensor,
    sigma_pi: float,
    gamma: float,
    max_eval_policies: int = 256,
    *,
    mixture: bool = False,
) -> torch.Tensor:
    """J_1000 of every frozen policy. max_eval_policies bounds chunk memory only."""
    if not len(m_pi_batch) or max_eval_policies < 1:
        raise ValueError("Return evaluation requires policies and a positive chunk size")
    den_gate = math.sqrt(1.0 + sigma_pi * sigma_pi)
    direction, bias = env_gpu["direction"], env_gpu["bias"]
    gate = torch.special.ndtr((direction * m_pi_batch + bias) / den_gate)
    if mixture:
        base = env_gpu["delta_m"]
        scale0 = math.sqrt(1.0 + env_gpu["sigma_mu"] ** 2)
        gate0 = torch.special.ndtr((direction * base + bias) / scale0)
        gate = 0.75 * gate + 0.25 * gate0

    if env_idx == 0:
        reward = torch.exp(-0.5 * ((m_pi_batch - env_gpu["states"]) / den_gate).square()) / den_gate
        if mixture:
            r0 = torch.exp(-0.5 * ((base - env_gpu["states"]) / scale0).square()) / scale0
            reward = 0.75 * reward + 0.25 * r0
        # p_t = u_minus + f_t * du, f_0 = 1/2. Sum the two geometric series exactly.
        u = env_gpu["u_minus"]
        du = env_gpu["u_plus"] - u
        rate = 0.75 + 0.25 * (gate @ du)
        f_inf = 0.25 * (gate @ u) / (1.0 - rate)
        uniform_sum = (1.0 - gamma**RETURN_HORIZON) / (1.0 - gamma)
        transient_sum = (1.0 - (gamma * rate)**RETURN_HORIZON) / (1.0 - gamma * rate)
        f_sum = f_inf * uniform_sum + (0.5 - f_inf) * transient_sum
        return uniform_sum * (reward @ u) + f_sum * (reward @ du)

    sparse = _sparse_policy_values(env_gpu, gate, gamma)
    if sparse is not None:
        return sparse

    # The successor determines the reward. Compose the affine Bellman maps for
    # 1, 2, 4, ... steps, selecting the powers in the binary expansion of 1000.
    values = []
    for g in gate.split(max_eval_policies):
        transition = env_gpu["P0"] + g.unsqueeze(-1) * env_gpu["P_diff"]
        block = (transition @ env_gpu["rewards"]).unsqueeze(-1)
        power = gamma * transition
        value = torch.zeros_like(block)
        remaining = RETURN_HORIZON
        while remaining:
            if remaining & 1:
                value = block + power @ value
            remaining >>= 1
            if remaining:
                block = block + power @ block
                power = power @ power
        values.append(value.mean(dim=(1, 2)))
    return torch.cat(values)


def evaluate_policy_returns_gpu(
    env_gpu: Dict[str, Any], env_idx: int, m_pi_batch: torch.Tensor, sigma_pi: float,
    gamma: float, max_eval_policies: int = 256, *, mixture: bool = False,
) -> float:
    return float(_policy_values_gpu(env_gpu, env_idx, m_pi_batch, sigma_pi, gamma,
                                    max_eval_policies, mixture=mixture).mean().item())


def _sampled_return_check(
    env: Dict[str, Any], policy: torch.Tensor, sigma_pi: float,
    exact: torch.Tensor, seed: int, n: int, t: int,
) -> Dict[str, Any]:
    """One independent frozen-policy rollout per trajectory, on a separate random stream."""
    count = policy.shape[0]
    gen = torch.Generator(device=policy.device).manual_seed(seed)
    state = torch.randint(S, (count,), generator=gen, device=policy.device)
    total = policy.new_zeros(count)
    discount = 1.0
    draws = dict(generator=gen, device=policy.device, dtype=torch.float64)
    for _ in range(RETURN_HORIZON):
        action = gather_state_vec_gpu(policy, state) + sigma_pi * torch.randn(count, **draws)
        u0, u1, u2 = torch.rand((3, count), **draws)
        if env["env_idx"] == 0:
            reward = torch.exp(-0.5 * (action - env["states"][state]).square())
            slope = torch.where(u1 < torch.special.ndtr(action), 0.8 * torch.ones_like(action), -0.8 * torch.ones_like(action))
            ic = 1.0 - slope
            proposal = 2.0 * u2 / (ic + torch.sqrt(ic.square() + 4.0 * slope * u2))
            state = torch.where(u0 < 0.75, state, (S * proposal).long().clamp_(0, S - 1))
        else:
            gate = torch.special.ndtr(env["direction"][state] * action + env["bias"][state])
            step = torch.where(u1 < env["speed"][state], torch.where(u2 < 0.1 + 0.8 * gate, 1, -1), 0)
            state = torch.where(u0 < env["reset"], (S * u2).long(), (state + step).clamp_(0, S - 1))
            reward = env["rewards"][state]
        total += discount * reward
        discount *= RETURN_DISCOUNT
    diff = total - exact
    if not bool(torch.isfinite(diff).all()):
        raise FloatingPointError("Invalid sampled return")
    return {
        "n": n, "t": t, "trajectories": count, "seed": seed,
        "sample_mean": float(total.mean().item()), "exact_mean": float(exact.mean().item()),
        "mean_residual": float(diff.mean().item()),
        "residual_standard_error": float(diff.std(unbiased=True).item()) / math.sqrt(count) if count > 1 else None,
    }



def _root_symmetric(K: torch.Tensor) -> Tuple[torch.Tensor, int]:
    ev, vec = torch.linalg.eigh(0.5 * (K + K.T))
    rank = int((ev > 1.0e-10).sum().item())
    return (vec * ev.clamp_min(0.0).sqrt()) @ vec.T, rank


def _failure(blocks: Dict[str, Optional[torch.Tensor]]) -> Optional[Dict[str, Any]]:
    """Locate the first invalid block without dropping or replacing failed trajectories."""
    active = {name: v for name, v in blocks.items() if v is not None}
    flags = torch.stack([~torch.isfinite(v).all() for v in active.values()])
    if not bool(flags.any()):
        return None
    name = tuple(active)[int(flags.nonzero()[0].item())]
    v = active[name]
    bad = (~torch.isfinite(v)).reshape(v.shape[0], -1).any(dim=1)
    return {
        "block": name, "reason": "nonfinite", "count": int(bad.sum().item()),
        "first_trajectory": int(bad.nonzero()[0].item()),
    }


def _split_dominance(centered: torch.Tensor, root: torch.Tensor, names: Tuple[str, ...],
                     n: int, t: int) -> Dict[str, Any]:
    """Largest individual contribution to the physical covariance trace, zero-based."""
    physical = centered @ root
    blocks = {}
    for label, v in [("joint", physical), *zip(names, physical.split(S, dim=1))]:
        scale = v.abs().max()
        if not bool(scale > 0):
            blocks[label] = None
            continue
        squares = (v / scale).square().sum(dim=1)
        idx = int(squares.argmax().item())
        blocks[label] = dict(trajectory_index=idx, share_pct=float((squares[idx] / squares.sum()).item()) * 100)
    return dict(n=n, t=t, blocks=blocks)


def _split_discrepancy(diff: torch.Tensor, full: torch.Tensor) -> Optional[float]:
    # Covariance entries can be finite even when the sum of their squares overflows.
    scale = torch.maximum(diff.abs().max(), full.abs().max())
    if not bool(torch.isfinite(scale)):
        raise FloatingPointError("Nonfinite half-split matrix")
    if not bool(scale > 0.0):
        return None
    denom = torch.linalg.norm(full / scale)
    if not bool(denom > 0.0):
        return None
    return float((50.0 * torch.linalg.norm(diff / scale) / denom).item())


# BEGIN_MICRO_NORM_RETRY
def _retry_centered_covariance(centered: torch.Tensor) -> torch.Tensor:
    """Give the unnormalized sum enough headroom for R terms before division."""
    n = centered.shape[0]
    scale = math.ldexp(1.0, (n.bit_length() + 1) // 2 + 1)
    unit = centered / scale
    return (unit.T @ unit) * (scale * scale / max(n - 1, 1))


def _retry_largest_variance(values: torch.Tensor) -> float:
    n = values.shape[0]
    scale = math.ldexp(1.0, (n.bit_length() + 1) // 2 + 1)
    return float((values / scale).var(dim=0, unbiased=True).max().item()) * scale * scale


def _retry_sector_norms(point: Dict[str, Any], sector: str, charge: torch.Tensor,
                        root: torch.Tensor, offset: float = 0.0) -> None:
    """Retry only nonfinite norm reductions, keeping the original physical offset."""
    norm, rms = sector + "_norm", sector + "_rms"
    need_mean = not math.isfinite(point[norm])
    need_rms = rms in point and not math.isfinite(point[rms])
    if not (need_mean or need_rms):
        return

    # The sum of squares can exceed FP64 while the mean and RMS still fit.
    # Divide both the coefficients and the fixed coordinate by the same power of two.
    peak = max(float(charge.abs().amax().item()), abs(offset))
    if not math.isfinite(peak) or peak <= 1.0:
        return
    scale = math.ldexp(1.0, math.frexp(peak)[1] - 1)
    c, b = charge / scale, offset / scale
    squared = (b * b + 2.0 * b * c.sum(dim=1) + (c @ root).square().sum(dim=1)).clamp_min(0.0)
    if need_mean:
        point[norm] = scale * float(squared.sqrt().mean().item())
    if need_rms:
        point[rms] = scale * float(squared.mean().sqrt().item())


# END_MICRO_NORM_RETRY
# === BEGIN_AGENT_MICRO_SLOT ===
def microscopic_batch_step_gpu(
    *,
    trace_batch_rms: Optional[torch.Tensor] = None, env_idx: int,
    env_gpu: Dict[str, Any],
    s_cur: torch.Tensor,
    F_cur: torch.Tensor,
    V_cur: torch.Tensor,
    Mpi_cur: torch.Tensor,
    Mmu_cur: torch.Tensor,
    Y_field_cur: Optional[torch.Tensor],
    Feta_cur: Optional[torch.Tensor],
    gamma: float,
    sigma_pi: float,
    sigma_mu: float,
    batch_B: int,
    eta_w: float,
    eta_pi: float,
    eta_y: float,
    eta_f: float,
    eta_mu_track: float,
    gen: torch.Generator,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, Optional[torch.Tensor], Optional[torch.Tensor], torch.Tensor, torch.Tensor]:
    device = s_cur.device
    R_cnt = int(s_cur.shape[0])
    S = int(Mpi_cur.shape[1])
    reset_prob = float(env_gpu['reset'])
    inv_sigma_pi_sq = 1.0 / (sigma_pi * sigma_pi)
    log_sigma_ratio = torch.log(
        torch.tensor(sigma_mu / sigma_pi, dtype=torch.float64, device=device)
    )

    q_cur, q_cdf_cur, interest_cur = batched_behavior_laws_gpu(
        env_gpu, Mpi_cur, Mmu_cur, gamma, sigma_pi, sigma_mu
    )

    Fexact_cur = None
    if 'exact' in (KC_MODE, KA_MODE):
        Fexact_cur = batched_exact_occupancy_gpu(
            env_gpu, Mpi_cur, gamma, sigma_pi, Mmu_cur=Mmu_cur, q_override=q_cur
        )

    if SAMPLING_MODE == 'T':
        s_work = torch.randint(
            0, S, (R_cnt,), dtype=torch.int64, device=device, generator=gen
        )
        if 'trace' in (KC_MODE, KA_MODE):
            F_work = gather_state_vec_gpu(interest_cur, s_work).clone()
        else:
            F_work = F_cur
    else:
        s_work = s_cur
        F_work = F_cur

    dC_w = torch.zeros((R_cnt, S), dtype=torch.float64, device=device)
    dC_pi = torch.zeros((R_cnt, S), dtype=torch.float64, device=device)
    dC_mu = torch.zeros((R_cnt, S), dtype=torch.float64, device=device)
    dC_y = (
        torch.zeros((R_cnt, S), dtype=torch.float64, device=device)
        if SOLVER_MODE in ('G2', 'TC')
        else None
    )
    dC_eta = (
        torch.zeros((R_cnt, S), dtype=torch.float64, device=device)
        if 'learned' in (KC_MODE, KA_MODE)
        else None
    )

    if trace_batch_rms is not None:
        trace_batch_rms.zero_()
    for _b in range(batch_B):
        if trace_batch_rms is not None:
            torch.hypot(trace_batch_rms, F_work / math.sqrt(batch_B), out=trace_batch_rms)
        if SAMPLING_MODE == 'I':
            u_s = torch.rand(
                (R_cnt,), dtype=torch.float64, device=device, generator=gen
            )
            s_b = sample_iid_states_gpu(q_cdf_cur, u_s)
        else:
            s_b = s_work

        xi = torch.randn(
            (R_cnt,), dtype=torch.float64, device=device, generator=gen
        )
        u0 = torch.rand(
            (R_cnt,), dtype=torch.float64, device=device, generator=gen
        )
        u1 = torch.rand(
            (R_cnt,), dtype=torch.float64, device=device, generator=gen
        )
        u2 = torch.rand(
            (R_cnt,), dtype=torch.float64, device=device, generator=gen
        )

        s_b_idx = s_b.unsqueeze(1)
        m_pi_s = Mpi_cur.gather(1, s_b_idx).squeeze(1)
        m_mu_s = Mmu_cur.gather(1, s_b_idx).squeeze(1)

        a = m_mu_s + sigma_mu * xi
        u_pi = (m_mu_s - m_pi_s) + sigma_mu * xi
        rho = torch.exp(
            log_sigma_ratio
            + 0.5 * (xi * xi - (u_pi * u_pi) * inv_sigma_pi_sq)
        )

        if env_idx == 0:
            x_s = env_gpu['states'][s_b]
            slope = torch.where(
                u1 < torch.special.ndtr(a),
                torch.full_like(a, 0.8),
                torch.full_like(a, -0.8),
            )
            ic = 1.0 - slope
            t_val = 2.0 * u2 / (
                ic + torch.sqrt(ic * ic + 4.0 * slope * u2)
            )
            prop = torch.clamp((t_val * S).to(torch.int64), 0, S - 1)
            sp_b = torch.where(u0 < 0.75, s_b, prop)
            rwd = torch.exp(-0.5 * (a - x_s) * (a - x_s))
        else:
            direction = env_gpu['direction']
            bias = env_gpu['bias']
            speed = env_gpu['speed']
            rewards = env_gpu['rewards']
            right = u2 < (
                0.1
                + 0.8 * torch.special.ndtr(direction[s_b] * a + bias[s_b])
            )
            step_dir = torch.where(
                u1 < speed[s_b],
                torch.where(
                    right, torch.ones_like(s_b), -torch.ones_like(s_b)
                ),
                torch.zeros_like(s_b),
            )
            reset_sp = torch.clamp((u2 * S).to(torch.int64), 0, S - 1)
            local_sp = torch.clamp(s_b + step_dir, 0, S - 1)
            sp_b = torch.where(u0 < reset_prob, reset_sp, local_sp)
            rwd = rewards[sp_b]

        sp_b_idx = sp_b.unsqueeze(1)
        V_s = V_cur.gather(1, s_b_idx).squeeze(1)
        V_sp = V_cur.gather(1, sp_b_idx).squeeze(1)
        delta = rwd + gamma * V_sp - V_s

        Feta_s = None
        if 'learned' in (KC_MODE, KA_MODE) and Feta_cur is not None:
            Feta_s = Feta_cur.gather(1, s_b_idx).squeeze(1)

        if KC_MODE == 'unit':
            kc_val = torch.ones((R_cnt,), dtype=torch.float64, device=device)
        elif KC_MODE == 'fixed':
            kc_val = env_gpu['fixed_mult'][s_b]
        elif KC_MODE == 'exact':
            kc_val = (
                Fexact_cur.gather(1, s_b_idx).squeeze(1)
                if Fexact_cur is not None
                else torch.ones((R_cnt,), dtype=torch.float64, device=device)
            )
        elif KC_MODE == 'trace':
            kc_val = F_work
        elif KC_MODE == 'learned':
            kc_val = (
                Feta_s
                if Feta_s is not None
                else torch.ones((R_cnt,), dtype=torch.float64, device=device)
            )
        else:
            kc_val = torch.ones((R_cnt,), dtype=torch.float64, device=device)

        if KA_MODE == 'unit':
            ka_val = torch.ones((R_cnt,), dtype=torch.float64, device=device)
        elif KA_MODE == 'fixed':
            ka_val = env_gpu['fixed_mult'][s_b]
        elif KA_MODE == 'exact':
            ka_val = (
                Fexact_cur.gather(1, s_b_idx).squeeze(1)
                if Fexact_cur is not None
                else torch.ones((R_cnt,), dtype=torch.float64, device=device)
            )
        elif KA_MODE == 'trace':
            ka_val = F_work
        elif KA_MODE == 'learned':
            ka_val = (
                Feta_s
                if Feta_s is not None
                else torch.ones((R_cnt,), dtype=torch.float64, device=device)
            )
        else:
            ka_val = torch.ones((R_cnt,), dtype=torch.float64, device=device)

        scale_w = eta_w / batch_B
        if SOLVER_MODE == 'TD':
            inc_w = scale_w * kc_val * rho * delta
            dC_w.scatter_add_(1, s_b_idx, inc_w.unsqueeze(1))
        elif SOLVER_MODE == 'G2':
            y_s = (
                Y_field_cur.gather(1, s_b_idx).squeeze(1)
                if Y_field_cur is not None
                else torch.zeros((R_cnt,), dtype=torch.float64, device=device)
            )
            base_w = scale_w * kc_val * rho * y_s
            dC_w.scatter_add_(1, s_b_idx, base_w.unsqueeze(1))
            dC_w.scatter_add_(1, sp_b_idx, (-gamma * base_w).unsqueeze(1))
            if dC_y is not None:
                fy = (eta_y / batch_B) * kc_val * (rho * delta - y_s)
                dC_y.scatter_add_(1, s_b_idx, fy.unsqueeze(1))
        elif SOLVER_MODE == 'TC':
            y_s = (
                Y_field_cur.gather(1, s_b_idx).squeeze(1)
                if Y_field_cur is not None
                else torch.zeros((R_cnt,), dtype=torch.float64, device=device)
            )
            inc_w = scale_w * kc_val * rho * delta
            dC_w.scatter_add_(1, s_b_idx, inc_w.unsqueeze(1))
            inc_w_sp = -scale_w * gamma * kc_val * rho * y_s
            dC_w.scatter_add_(1, sp_b_idx, inc_w_sp.unsqueeze(1))
            if dC_y is not None:
                fy = (eta_y / batch_B) * kc_val * (rho * delta - y_s)
                dC_y.scatter_add_(1, s_b_idx, fy.unsqueeze(1))
        else:
            inc_w = scale_w * kc_val * rho * delta
            dC_w.scatter_add_(1, s_b_idx, inc_w.unsqueeze(1))

        raw_pi = (
            (eta_pi / batch_B)
            * ka_val
            * rho
            * delta
            * (u_pi * inv_sigma_pi_sq)
        )
        inc_pi = torch.where(
            rho == 0.0,
            torch.zeros_like(raw_pi),
            raw_pi,
        )
        dC_pi.scatter_add_(1, s_b_idx, inc_pi.unsqueeze(1))

        if 'learned' in (KC_MODE, KA_MODE) and dC_eta is not None:
            i_sp = gather_state_vec_gpu(interest_cur, sp_b)
            Feta_sp = (
                Feta_cur.gather(1, sp_b_idx).squeeze(1)
                if Feta_cur is not None
                else torch.ones((R_cnt,), dtype=torch.float64, device=device)
            )
            Feta_s_val = (
                Feta_s
                if Feta_s is not None
                else torch.ones((R_cnt,), dtype=torch.float64, device=device)
            )
            f_eta_inc = (eta_f / batch_B) * (
                i_sp + gamma * rho * Feta_s_val - Feta_sp
            )
            dC_eta.scatter_add_(1, sp_b_idx, f_eta_inc.unsqueeze(1))

        if 'trace' in (KC_MODE, KA_MODE):
            F_work = gather_state_vec_gpu(interest_cur, sp_b) + gamma * rho * F_work

        s_work = sp_b

    return dC_w, dC_pi, dC_mu, dC_y, dC_eta, s_work, F_work
# === END_AGENT_MICRO_SLOT ===


@torch.no_grad()
def run_micro_mc_condition(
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
    seed: int = 20261208,
    table_seed: int = 0,
    device_str: str = "cuda",
    verify_explicit_10k_projection: bool = False,
    verify_sampled_return: bool = False,
) -> Dict[str, Any]:
    t0 = time.monotonic()
    use_cuda = (device_str.startswith("cuda") and torch.cuda.is_available())
    device = torch.device("cuda:0" if use_cuda else "cpu")

    env_gpu = build_env_model(env_name, gamma, delta_m, sigma_pi, sigma_mu, device)
    env_idx = env_gpu["env_idx"]
    Phi_t = build_highdim_feature_table(feat_kind, "phi", N_dim, table_seed=table_seed, device=device)
    Psi_t = build_highdim_feature_table(feat_kind, "psi", N_dim, table_seed=table_seed, device=device)

    K_phi = (Phi_t @ Phi_t.T).contiguous()
    K_psi = (Psi_t @ Psi_t.T).contiguous()
    rt_phi, rank_phi = _root_symmetric(K_phi)
    rt_psi, rank_psi = _root_symmetric(K_psi)

    sec_names, sec_roles = active_movable_sectors()
    sec_grams = [K_phi if r == "phi" else K_psi for r in sec_roles]
    sec_roots = [rt_phi if r == "phi" else rt_psi for r in sec_roles]
    rt_blk = torch.block_diag(*sec_roots)
    K_blk = torch.block_diag(*sec_grams)

    L_steps = max(1, int(T_horizon) // int(batch_B))
    has_trace = "trace" in (KC_MODE, KA_MODE)
    has_y = SOLVER_MODE in ("G2", "TC")
    has_eta = "learned" in (KC_MODE, KA_MODE)
    has_exact = "exact" in (KC_MODE, KA_MODE)
    has_beta = BEHAVIOR_MODE in ("T", "D")

    gen = torch.Generator(device=device).manual_seed(int(seed) + env_idx * 1009 + int(batch_B) * 37)

    C_w = torch.zeros((R_traj, S), dtype=torch.float64, device=device)
    C_pi = torch.zeros((R_traj, S), dtype=torch.float64, device=device)
    C_mu = torch.zeros((R_traj, S), dtype=torch.float64, device=device)
    C_y = torch.zeros((R_traj, S), dtype=torch.float64, device=device) if has_y else None
    C_eta = torch.zeros((R_traj, S), dtype=torch.float64, device=device) if has_eta else None
    alpha_mu = 1.0
    alpha_pi_e0 = 0.0

    s_cur = torch.randint(0, S, (R_traj,), dtype=torch.int64, device=device, generator=gen)
    F_cur = env_gpu["interest"][s_cur].clone() if has_trace else torch.ones((R_traj,), dtype=torch.float64, device=device)
    trace_batch_rms = F_cur.abs()

    checkpoint_steps = sorted(list({0, 1, max(1, L_steps // 4), max(1, L_steps // 2), max(1, (3 * L_steps) // 4), L_steps}))
    eval_return_stride = max(1, L_steps // 20)

    curve: List[Dict[str, Any]] = []
    checkpoints: Dict[int, Dict[str, Any]] = {}
    empirical_breakdown_t: Optional[int] = None
    first_split_dominance = None
    numerical_overflow_t: Optional[int] = None
    failure = None
    last_ret_pi = 0.0
    last_ret_mu = 0.0
    return_snapshot = None

    def _assemble_active_joint() -> torch.Tensor:
        blocks: List[torch.Tensor] = [C_w, C_pi]
        if has_beta:
            blocks.append(C_mu)
        if has_y and C_y is not None:
            blocks.append(C_y)
        if has_eta and C_eta is not None:
            blocks.append(C_eta)
        return torch.cat(blocks, dim=1)

    for n in range(L_steps + 1):
        t_trans = n * batch_B
        failure = _failure({"w": C_w, "theta_pi": C_pi, "theta_mu": C_mu if has_beta else None,
                            "y": C_y, "eta": C_eta, "trace": F_cur if has_trace else None})
        if failure:
            numerical_overflow_t = t_trans
            break

        V_cur = C_w @ K_phi
        Mpi_cur = alpha_pi_e0 + (C_pi @ K_psi)
        Mmu_cur = alpha_mu * delta_m + (C_mu @ K_psi)
        Y_field = (C_y @ K_phi) if C_y is not None else None
        Feta_field = (1.0 + C_eta @ K_psi) if C_eta is not None else None

        failure = _failure({"V": V_cur, "m_pi": Mpi_cur, "m_mu": Mmu_cur,
                            "Y": Y_field, "F_eta": Feta_field})
        if failure:
            numerical_overflow_t = t_trans
            break

        w_sq = (C_w @ rt_phi).square().sum(dim=1).clamp_min(0.0)
        pi_sq = (alpha_pi_e0 ** 2 + 2.0 * alpha_pi_e0 * C_pi.sum(dim=1) + (C_pi @ rt_psi).square().sum(dim=1)).clamp_min(0.0)
        w_norm = float(w_sq.sqrt().mean().item())
        w_rms = float(w_sq.mean().sqrt().item())
        th_norm = float(pi_sq.sqrt().mean().item())
        th_rms = float(pi_sq.mean().sqrt().item())
        max_vs = float(Mpi_cur.var(dim=0, unbiased=True).max().item()) if R_traj > 1 else 0.0

        if BEHAVIOR_MODE == "B":
            c_mix = 0.75 * C_pi
            b0_mix = 0.75 * alpha_pi_e0 + 0.25 * delta_m
            mu_sq = (b0_mix ** 2 + 2.0 * b0_mix * c_mix.sum(dim=1) + (c_mix @ rt_psi).square().sum(dim=1)).clamp_min(0.0)
            mu_norm = float(mu_sq.sqrt().mean().item())
        else:
            b0_cur = alpha_mu * delta_m
            mu_sq = (b0_cur ** 2 + 2.0 * b0_cur * C_mu.sum(dim=1) + (C_mu @ rt_psi).square().sum(dim=1)).clamp_min(0.0)
            mu_norm = float(mu_sq.sqrt().mean().item())

        return_evaluated = n in (0, 1, L_steps) or n % eval_return_stride == 0
        if return_evaluated:
            target_values = _policy_values_gpu(env_gpu, env_idx, Mpi_cur, sigma_pi, RETURN_DISCOUNT)
            last_ret_pi = float(target_values.mean().item())
            if BEHAVIOR_MODE == "B":
                last_ret_mu = evaluate_policy_returns_gpu(env_gpu, env_idx, Mpi_cur, sigma_pi, RETURN_DISCOUNT, mixture=True)
            elif has_beta or n == 0:
                last_ret_mu = evaluate_policy_returns_gpu(env_gpu, env_idx, Mmu_cur, sigma_mu, RETURN_DISCOUNT)

        C_joint = _assemble_active_joint()
        half = R_traj // 2
        split_cov_pct = None
        if half >= 8 and n > 0:
            c0, c1 = C_joint[:half], C_joint[half : 2 * half]
            d0 = c0 - c0.mean(dim=0, keepdim=True)
            d1 = c1 - c1.mean(dim=0, keepdim=True)
            cov0 = (d0.T @ d0) / float(half - 1)
            cov1 = (d1.T @ d1) / float(half - 1)
            diff_phys = rt_blk @ (cov0 - cov1) @ rt_blk
            full_d = C_joint - C_joint.mean(dim=0, keepdim=True)
            full_phys = rt_blk @ ((full_d.T @ full_d) / float(R_traj - 1)) @ rt_blk
            # BEGIN_MICRO_NORM_RETRY
            if not bool(torch.isfinite(diff_phys).all() & torch.isfinite(full_phys).all()):
                cov0 = _retry_centered_covariance(d0)
                cov1 = _retry_centered_covariance(d1)
                diff_phys = rt_blk @ (cov0 - cov1) @ rt_blk
                full_phys = rt_blk @ _retry_centered_covariance(full_d) @ rt_blk
            # END_MICRO_NORM_RETRY
            try:
                split_cov_pct = _split_discrepancy(diff_phys, full_phys)
            except FloatingPointError:
                failure = {"block": "split_covariance", "reason": "nonfinite_reduction"}
                numerical_overflow_t = t_trans
                break

        pt: Dict[str, Any] = {
            "n": n,
            "t": t_trans,
            "w_norm": w_norm,
            "w_rms": w_rms,
            "theta_norm": th_norm,
            "theta_rms": th_rms,
            "mu_norm": mu_norm,
            "return_evaluated": return_evaluated,
            "return_pi": last_ret_pi if return_evaluated else None,
            "return_mu": last_ret_mu if return_evaluated else None,
            "max_vs": max_vs,
            "max_gap_var": (float((Mpi_cur - Mmu_cur).var(dim=0, unbiased=True).max().item())
                            if has_beta and R_traj > 1 else None),
            "half_split_cov_discrepancy_pct": split_cov_pct,
        }
        if has_y and C_y is not None:
            y_sq = (C_y @ rt_phi).square().sum(dim=1).clamp_min(0.0)
            pt["y_norm"] = float(y_sq.sqrt().mean().item())
            pt["y_rms"] = float(y_sq.mean().sqrt().item())
        if has_eta and C_eta is not None:
            eta_sq = (1.0 + 2.0 * C_eta.sum(dim=1) + (C_eta @ rt_psi).square().sum(dim=1)).clamp_min(0.0)
            pt["eta_norm"] = float(eta_sq.sqrt().mean().item())
            pt["eta_rms"] = float(eta_sq.mean().sqrt().item())
        if has_exact:
            f_ex = batched_exact_occupancy_gpu(env_gpu, Mpi_cur, gamma, sigma_pi, Mmu_cur=Mmu_cur)
            pt["exact_norm"] = float(torch.linalg.norm(f_ex, dim=1).mean().item())
        if has_trace:
            # F_obs remains the terminal value used by the particle functional.
            pt["terminal_trace_norm"] = float(F_cur.abs().mean().item())
            pt["trace_norm"] = float((trace_batch_rms.mean()).item())
            for trace_key, trace_values in (("terminal_trace_rms", F_cur), ("trace_rms", trace_batch_rms)):
                trace_scale = trace_values.abs().amax().clamp_min(1e-300)
                trace_unit = trace_values / trace_scale
                pt[trace_key] = float((trace_scale * (trace_unit.square().mean()).sqrt()).item())
        invalid = next((key for key, value in pt.items()
                        if isinstance(value, float) and not math.isfinite(value)), None)
        # BEGIN_MICRO_NORM_RETRY
        if invalid is not None:
            _retry_sector_norms(pt, "w", C_w, rt_phi)
            _retry_sector_norms(pt, "theta", C_pi, rt_psi, alpha_pi_e0)
            if BEHAVIOR_MODE == "B":
                _retry_sector_norms(pt, "mu", c_mix, rt_psi, b0_mix)
            else:
                _retry_sector_norms(pt, "mu", C_mu, rt_psi, b0_cur)
            if has_y and C_y is not None:
                _retry_sector_norms(pt, "y", C_y, rt_phi)
            if has_eta and C_eta is not None:
                _retry_sector_norms(pt, "eta", C_eta, rt_psi, 1.0)
            if has_trace and SAMPLING_MODE != "T":
                # Continuing traces use the scalar norm of F. T records its incoming and terminal RMS separately.
                _retry_sector_norms(pt, "trace", F_cur.reshape(-1, 1), F_cur.new_ones((1, 1)))
            if not math.isfinite(pt["max_vs"]):
                pt["max_vs"] = _retry_largest_variance(Mpi_cur)
            if has_beta and not math.isfinite(pt["max_gap_var"]):
                pt["max_gap_var"] = _retry_largest_variance(Mpi_cur - Mmu_cur)
            invalid = next((key for key, value in pt.items()
                            if isinstance(value, float) and not math.isfinite(value)), None)
        # END_MICRO_NORM_RETRY
        if invalid is not None:
            failure = {"block": invalid, "reason": "nonfinite_reduction"}
            numerical_overflow_t = t_trans
            break

        if n in checkpoint_steps:
            cbar_t = C_joint.mean(dim=0)
            dC = C_joint - cbar_t.unsqueeze(0)
            Vc_t = (dC.T @ dC) / float(max(R_traj - 1, 1))
            ubar_t = K_blk @ cbar_t
            Vu_t = K_blk @ Vc_t @ K_blk
            # BEGIN_MICRO_NORM_RETRY
            if not bool(torch.isfinite(Vc_t).all()):
                Vc_t = _retry_centered_covariance(dC)
                Vu_t = K_blk @ Vc_t @ K_blk
            # END_MICRO_NORM_RETRY
            if not bool(torch.isfinite(Vc_t).all() & torch.isfinite(Vu_t).all()
                        & torch.isfinite(cbar_t).all() & torch.isfinite(ubar_t).all()):
                failure = {"block": "checkpoint", "reason": "nonfinite_reduction"}
                numerical_overflow_t = t_trans
                break
            checkpoints[n] = {
                "cbar": cbar_t.detach().cpu(),
                "Vc": Vc_t.detach().cpu(),
                "ubar": ubar_t.detach().cpu(),
                "Vu": Vu_t.detach().cpu(),
                "sector_names": sec_names,
                "sector_gram_roles": sec_roles,
            }
            if has_beta:
                checkpoints[n].update(alpha_pi_e0=float(alpha_pi_e0), alpha_mu=float(alpha_mu))

        curve.append(pt)
        if empirical_breakdown_t is None and split_cov_pct is not None and split_cov_pct > 50.0:
            empirical_breakdown_t = t_trans
            first_split_dominance = _split_dominance(full_d, rt_blk, sec_names, n, t_trans)
        if verify_sampled_return and return_evaluated:
            return_snapshot = (Mpi_cur, target_values, n, t_trans)
        if n < L_steps:
            dC_w, dC_pi, dC_mu, dC_y, dC_eta, s_cur, F_cur = microscopic_batch_step_gpu(
                env_idx=env_idx,
                env_gpu=env_gpu,
                s_cur=s_cur,
                F_cur=F_cur,
                V_cur=V_cur,
                Mpi_cur=Mpi_cur,
                Mmu_cur=Mmu_cur,
                Y_field_cur=Y_field,
                Feta_cur=Feta_field,
                gamma=gamma,
                sigma_pi=sigma_pi,
                sigma_mu=sigma_mu,
                batch_B=batch_B,
                eta_w=eta_w,
                eta_pi=eta_pi,
                eta_y=eta_y,
                eta_f=eta_f,
                eta_mu_track=eta_mu_track,
                trace_batch_rms=trace_batch_rms, gen=gen,
            )
            # Both deterministic updates read the same pre-batch pair.
            C_pi_old = C_pi
            C_mu_old = C_mu
            alpha_pi_old = alpha_pi_e0
            alpha_mu_old = alpha_mu

            C_w.add_(dC_w)
            C_pi = C_pi_old + dC_pi
            if BEHAVIOR_MODE == "D":
                pull_rate = eta_pi * 0.05
                C_pi.add_(pull_rate * (C_mu_old - C_pi_old))
                alpha_pi_e0 = alpha_pi_old + pull_rate * (alpha_mu_old * delta_m - alpha_pi_old)

            if has_beta:
                C_mu = (1.0 - eta_mu_track) * C_mu_old + eta_mu_track * C_pi_old
                alpha_mu = (1.0 - eta_mu_track) * alpha_mu_old + (
                    eta_mu_track * alpha_pi_old / delta_m if abs(delta_m) > 1e-30 else 0.0
                )
            else:
                C_mu.add_(dC_mu)

            if C_y is not None and dC_y is not None:
                C_y.add_(dC_y)
            if C_eta is not None and dC_eta is not None:
                C_eta.add_(dC_eta)

    sampled_return = None
    if return_snapshot is not None:
        policy, values, snap_n, snap_t = return_snapshot
        sampled_return = _sampled_return_check(env_gpu, policy, sigma_pi, values,
                                               seed + 2000003, snap_n, snap_t)
    explicit_span_residual = None
    if verify_explicit_10k_projection and curve and failure is None:
        # Explicit N-dimensional projections in trajectory chunks.
        explicit_span_residual = max(
            float((((c @ Phi_t) @ Phi_t.T) - c @ K_phi).abs().max().item())
            for c in C_w.split(256)
        )

    K_phi_cpu = K_phi.detach().cpu()
    K_psi_cpu = K_psi.detach().cpu()
    K_blk_cpu = K_blk.detach().cpu()
    if not checkpoints:
        raise FloatingPointError(f"Invalid initial configuration: {failure}")
    cbar_fin = checkpoints[max(checkpoints.keys())]["cbar"]
    fin_norm2 = float((cbar_fin @ K_blk_cpu @ cbar_fin).item())
    fin_scale = 1.0
    # BEGIN_MICRO_NORM_RETRY
    if not math.isfinite(fin_norm2):
        # A common large displacement cancels in the covariance. Its mean
        # can still have a finite norm whose square is outside FP64.
        peak = float(cbar_fin.abs().amax().item())
        fin_scale = math.ldexp(1.0, math.frexp(peak)[1] - 1)
        unit = cbar_fin / fin_scale
        fin_norm2 = float((unit @ K_blk_cpu @ unit).item())
    # END_MICRO_NORM_RETRY
    if not math.isfinite(fin_norm2):
        raise FloatingPointError("Nonfinite final charge mean norm")
    fin_norm = fin_scale * math.sqrt(max(0.0, fin_norm2))
    if not math.isfinite(fin_norm):
        raise FloatingPointError("Nonfinite final charge mean norm")

    return {
        "config_id": CONFIG_ID,
        "active_movable_sectors": list(sec_names),
        "sector_gram_roles": list(sec_roles),
        "env": env_name,
        "feature": feat_kind,
        "N_dim": N_dim,
        "table_seed": table_seed,
        "effective_gram_rank_phi": rank_phi,
        "effective_gram_rank_psi": rank_psi,
        "R_traj": R_traj,
        "T_horizon": T_horizon,
        "batch_B": batch_B,
        "curve": curve,
        "checkpoints": checkpoints,
        "K_phi": K_phi_cpu,
        "K_psi": K_psi_cpu,
        "final_cbar_norm": fin_norm,
        "empirical_breakdown_t": empirical_breakdown_t,
        "first_split_dominance": first_split_dominance,
        "numerical_overflow_t": numerical_overflow_t,
        "failure": failure,
        "return_protocol": "J1000_uniform_gamma_0.995",
        "sampled_target_return": sampled_return,
        "explicit_10k_span_residual": explicit_span_residual,
        "elapsed_sec": round(time.monotonic() - t0, 4),
    }
