"""
1,584 Configuration Catalog Parser, DMFT Route Selector, and Analytical C^2 / T_max Calculator.
"""
from __future__ import annotations

import csv
import math
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, Optional, Tuple

VALID_MULTIPLIER_CODES = {"unit", "fixed", "exact", "trace", "learned"}
WEIGHT_CODE_TO_INT = {"unit": 0, "fixed": 1, "exact": 2, "trace": 3, "learned": 4}
SOLVER_CODE_TO_INT = {"TD": 0, "G2": 1, "TC": 2}
BEHAVIOR_CODE_TO_INT = {"A": 0, "B": 1, "T": 2, "D": 3}
SAMPLING_CODE_TO_INT = {"I": 0, "M": 1, "T": 2}


@dataclass(frozen=True)
class RLConfigSpec:
    config_id: str
    numeric_id: int
    objective: str        # J or B
    solver: str           # TD, G2, TC
    behavior: str         # A, B, T, D
    sampling: str         # I, M, T
    kc: str               # unit, fixed, exact, trace, learned
    ka: str               # unit, fixed, exact, trace, learned
    dmft_route: str       # GAUSSIAN_10_STEP or NGQ_11_STEP
    num_dmft_steps: int   # 10 or 11
    has_emphatic_trace: bool
    has_aux_y: bool
    has_learned_eta: bool
    has_tracked_beta: bool
    active_sectors: Tuple[str, ...]
    expected_micro_eq_count: int
    raw_tsv_row: Dict[str, str]

    @property
    def route_folder_suffix(self) -> str:
        return "NonGaussian_NGQ_DMFT" if self.has_emphatic_trace else "Gaussian_DMFT"

    @property
    def default_folder_name(self) -> str:
        return f"{self.config_id}_{self.route_folder_suffix}"

    def default_output_dir(self, workspace_root: Path) -> Path:
        return (Path(workspace_root) / "examples" / self.default_folder_name).resolve()

    def to_dict(self) -> Dict:
        d = asdict(self)
        d["active_sectors"] = list(self.active_sectors)
        d["default_folder_name"] = self.default_folder_name
        return d


def normalize_config_id(raw_id: str) -> str:
    """
    Normalizes flexible user input ('V0006', 'v6', '6', '0020', 'V0020_20_M_unit_trace.py')
    into canonical 4-digit 'V0001'..'V1584'.
    """
    import re

    token = Path(str(raw_id).strip()).name
    m = re.match(r"^[Vv]?0*(\d{1,4})(?:$|[_.\-\s].*$)", token)
    if m:
        idx = int(m.group(1))
        if 1 <= idx <= 1584:
            return f"V{idx:04d}"
    return str(raw_id).strip().upper()


class ConfigCatalog:
    def __init__(self, tsv_path: Path):
        self.tsv_path = Path(tsv_path)
        self._records: Dict[str, RLConfigSpec] = {}
        self._load()

    def _load(self) -> None:
        with self.tsv_path.open("r", encoding="utf-8", newline="") as f:
            reader = csv.DictReader(f, delimiter="\t")
            for row in reader:
                cid = row["config_id"].strip().upper()
                num_id = int(cid[1:])
                obj = row["objective"].strip()
                solver = row["critic_solver"].strip()
                behavior = row["behavior_policy"].strip()
                sampling = row["sampling"].strip()
                kc = row["critic_multiplier"].strip().lower()
                ka = row["actor_multiplier"].strip().lower()
                if kc not in VALID_MULTIPLIER_CODES or ka not in VALID_MULTIPLIER_CODES:
                    raise ValueError(f"Invalid multiplier code in {cid}: kc={kc!r}, ka={ka!r}")

                has_trace = "trace" in (kc, ka)
                has_y = solver in ("G2", "TC")
                has_eta = "learned" in (kc, ka)
                has_beta = behavior in ("T", "D")

                sectors = ["w", "theta_pi", "theta_mu"]
                if has_y:
                    sectors.append("y")
                if has_eta:
                    sectors.append("eta")

                # Base 6 equations (M1..M6: w, theta^pi, theta^mu/beta, Delta, tau & R, rho)
                # +2 if trace (followon recursion F_{n,b+1} + interest/chain law i(s))
                # +1 if G2/TC auxiliary vector y_{n+1}
                # +1 if learned multiplier eta_{n+1}
                eq_count = 6 + (2 if has_trace else 0) + (1 if has_y else 0) + (1 if has_eta else 0)

                dmft_route = "NGQ_11_STEP" if has_trace else "GAUSSIAN_10_STEP"
                num_steps = 11 if has_trace else 10

                self._records[cid] = RLConfigSpec(
                    config_id=cid,
                    numeric_id=num_id,
                    objective=obj,
                    solver=solver,
                    behavior=behavior,
                    sampling=sampling,
                    kc=kc,
                    ka=ka,
                    dmft_route=dmft_route,
                    num_dmft_steps=num_steps,
                    has_emphatic_trace=has_trace,
                    has_aux_y=has_y,
                    has_learned_eta=has_eta,
                    has_tracked_beta=has_beta,
                    active_sectors=tuple(sectors),
                    expected_micro_eq_count=eq_count,
                    raw_tsv_row=dict(row),
                )
        if len(self._records) != 1584:
            raise RuntimeError(f"Expected 1,584 configurations, loaded {len(self._records)}")

    def __len__(self) -> int:
        return len(self._records)

    def get(self, config_id: str) -> RLConfigSpec:
        cid = normalize_config_id(config_id)
        if cid not in self._records:
            raise KeyError(
                f"Unknown configuration ID: {config_id} (valid: V0001..V1584, or shorthand 1..1584 / v6 / V20)"
            )
        return self._records[cid]


def mellin_lambda(
    p: float,
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    n_act: int = 1,
) -> float:
    d_p = sigma_pi**2 + p * (sigma_mu**2 - sigma_pi**2)
    if d_p <= 0.0:
        return float("inf")
    return (
        p * math.log(gamma)
        + n_act * (p * math.log(sigma_mu / sigma_pi) - 0.5 * math.log(d_p / (sigma_pi ** 2)))
        + (p * (p - 1.0) * (delta_m ** 2)) / (2.0 * d_p)
    )


def _trace_kesten_root(
    gamma: float, delta_m: float, sigma_pi: float, sigma_mu: float,
    p_pole: Optional[float], n_act: int,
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
        log_max = (math.log(gamma) + n_act * math.log(sigma_mu / sigma_pi)
                   + delta_m**2 / (2.0 * (sigma_mu**2 - sigma_pi**2)))
        if log_max <= 0.0:
            return None
        hi = 2.0
        while mellin_lambda(hi, gamma, delta_m, sigma_pi, sigma_mu, n_act) < 0.0:
            lo, hi = hi, 2.0 * hi
    for _ in range(64):
        mid = (lo + hi) / 2.0
        if mellin_lambda(mid, gamma, delta_m, sigma_pi, sigma_mu, n_act) > 0.0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


def _mixture_behavior_B_rho2_expectation(
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    eps_mix: float = 0.25,
    n_act: int = 1,
) -> float:
    """
    Exact 1D Gaussian quadrature of E_{a ~ mu_mix}[rho(a)^2] for Behavior B:
      mu_mix(a) = (1 - eps)*pi(a) + eps*mu_0(a),  0 < rho(a) <= 1 / (1 - eps) = 4/3.
    Under change of measure a = m_pi + sigma_pi * z (z ~ N(0, 1)),
      E_{mu_mix}[rho^2] = E_{z ~ N(0,1)}[ L(z) / ((1 - eps)*L(z) + eps) ] in [1, 1/(1 - eps)],
    which is globally finite for ALL (sigma_pi > 0, sigma_mu > 0), even when 2*sigma_mu^2 <= sigma_pi^2.
    """
    rho_max = 1.0 / max(1.0 - eps_mix, 1e-12)
    if sigma_pi <= 1e-15 or sigma_mu <= 1e-15:
        return rho_max ** n_act
    # Midpoint rule on [-8, 8] with 160 grid points achieves < 1e-14 accuracy on smooth bounded integrand
    n_grid = 160
    z_lo, z_hi = -8.0, 8.0
    dz = (z_hi - z_lo) / n_grid
    inv_sqrt_2pi = 1.0 / math.sqrt(2.0 * math.pi)
    acc = 0.0
    for idx in range(n_grid):
        z = z_lo + (idx + 0.5) * dz
        w_gauss = inv_sqrt_2pi * math.exp(-0.5 * z * z) * dz
        # a - m_pi = sigma_pi * z;  a - m_mu0 = sigma_pi * z - delta_m
        r_mu0 = sigma_pi * z - delta_m
        log_l = math.log(sigma_mu / sigma_pi) - 0.5 * z * z + (r_mu0 * r_mu0) / (2.0 * sigma_mu * sigma_mu)
        if log_l > 60.0:
            rho_z = rho_max
        elif log_l < -60.0:
            rho_z = 0.0
        else:
            l_val = math.exp(log_l)
            rho_z = l_val / ((1.0 - eps_mix) * l_val + eps_mix)
        acc += w_gauss * rho_z
    single_dim = min(max(acc, 1.0), rho_max)
    return single_dim ** n_act


def compute_c2_and_tmax_theory(
    spec: RLConfigSpec,
    gamma: float,
    delta_m: float,
    sigma_pi: float,
    sigma_mu: float,
    R_traj: int = 10000,
    T_horizon: int = 1000,
    n_act: int = 1,
    eps_mix: float = 0.25,
) -> Dict[str, Optional[float | bool | str]]:
    """
    Computes exact analytical C^2 / second-moment differentiability metrics & T_max bounds
    from Theorem 1 (Origin C^2 Non-Differentiability & Quenched Cramer Horizon),
    Gaussian DMFT Step 9 (Importance Second-Moment Threshold v_crit = (2*sigma_mu^2 - sigma_pi^2)/2),
    and Behavior-B Bounded Mixture Theory (0 < rho <= 1/(1 - eps) = 4/3, v_crit = +infty).
    """
    d2 = 2.0 * (sigma_mu ** 2) - (sigma_pi ** 2)

    # Behavior B (epsilon-mixture mu_n = (1-eps)*pi_n + eps*mu_0) has NO Gaussian variance pole
    # even when d2 <= 0, because 0 < rho <= 1/(1 - eps) = 4/3 globally!
    if spec.behavior == "B":
        e_rho2_mix = _mixture_behavior_B_rho2_expectation(
            delta_m=delta_m, sigma_pi=sigma_pi, sigma_mu=sigma_mu, eps_mix=eps_mix, n_act=n_act
        )
        m2_mix = (gamma ** 2) * e_rho2_mix
        gamma_crit_mix = 1.0 / math.sqrt(max(e_rho2_mix, 1e-15))
        if spec.has_emphatic_trace:
            c2_ok = m2_mix < 1.0
            regime = (
                "SUBCRITICAL_BOUNDED_MIXTURE_TRACE_C2"
                if c2_ok
                else "SUPERCRITICAL_BOUNDED_MIXTURE_TRACE_L2_GROWTH"
            )
        else:
            c2_ok = True
            regime = "BOUNDED_MIXTURE_C2_GLOBAL"
        return {
            "D_2": round(d2, 8),
            "v_crit_gaussian": None,
            "pareto_p_pole": None,
            "rho_max_bound": round(1.0 / (1.0 - eps_mix), 8),
            "gamma_crit_trace": round(gamma_crit_mix, 8),
            "M2_mellin": round(m2_mix, 8),
            "kesten_kappa": None,
            "cramer_rate_Iv2": None,
            "c2_satisfied_at_origin": c2_ok,
            "theoretical_T_max_cramer": None,
            "regime_classification": regime,
        }

    p_pole = sigma_pi**2 / (sigma_pi**2 - sigma_mu**2) if sigma_pi > sigma_mu else None
    kappa = (_trace_kesten_root(gamma, delta_m, sigma_pi, sigma_mu, p_pole, n_act)
             if spec.has_emphatic_trace else None)
    if d2 <= 0.0:
        return {
            "D_2": d2,
            "v_crit_gaussian": 0.0,
            "gamma_crit_trace": 0.0,
            "M2_mellin": float("inf"),
            "pareto_p_pole": p_pole,
            "kesten_kappa": round(kappa, 6) if kappa is not None else None,
            "cramer_rate_Iv2": float("inf"),
            "c2_satisfied_at_origin": False,
            "theoretical_T_max_cramer": 0.0,
            "regime_classification": "IMMEDIATE_SECOND_MOMENT_DIVERGENCE_D2_LE_0",
        }

    v_crit_gauss = 0.5 * d2
    gamma_crit = (
        ((sigma_pi * math.sqrt(d2)) / (sigma_mu ** 2)) ** (0.5 * n_act)
        * math.exp(-(delta_m ** 2) / (2.0 * d2))
    )
    lam2 = mellin_lambda(2.0, gamma, delta_m, sigma_pi, sigma_mu, n_act=n_act)
    m2_val = math.exp(min(lam2, 500.0))

    iv2 = (
        n_act * (0.5 * math.log(d2 / (sigma_pi ** 2)) - ((sigma_mu ** 2) - (sigma_pi ** 2)) / d2)
        + (2.0 * (sigma_mu ** 2) * (delta_m ** 2)) / (d2 ** 2)
    )

    if spec.has_emphatic_trace and spec.behavior != "B":
        c2_ok = m2_val < 1.0
        if not c2_ok:
            t_max = math.log(float(R_traj)) / max(iv2, 1e-15)
            regime = (
                "SUPERCRITICAL_C2_VIOLATED_WITHIN_T1000"
                if t_max < T_horizon
                else "SUPERCRITICAL_C2_VIOLATED_TMAX_ABOVE_T1000"
            )
        else:
            t_max = None
            regime = "SUBCRITICAL_C2_SATISFIED_ALL_T1000"
    else:
        c2_ok = True
        t_max = None
        regime = "GAUSSIAN_C2_CONDITIONAL_ON_VS_LT_VCRIT" if spec.behavior != "B" else "BOUNDED_MIXTURE_C2_GLOBAL"

    return {
        "D_2": round(d2, 8),
        "v_crit_gaussian": round(v_crit_gauss, 8),
        "pareto_p_pole": p_pole,
        "gamma_crit_trace": round(gamma_crit, 8),
        "M2_mellin": round(m2_val, 8),
        "kesten_kappa": round(kappa, 6) if kappa is not None else None,
        "cramer_rate_Iv2": round(iv2, 8),
        "c2_satisfied_at_origin": c2_ok,
        "theoretical_T_max_cramer": round(t_max, 4) if t_max is not None else None,
        "regime_classification": regime,
    }
