"""Check the NGQ charge, scaled fluctuation and physical covariance conventions."""

import math
from pathlib import Path
import sys
import types
import unittest
from unittest.mock import patch

import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from agents.agent_compute_codes import _bind_skeleton_constants
from core.config_catalog import ConfigCatalog
from templates import remote_grid_runner as runner


CATALOG = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")
TEMPLATE = (ROOT / "src/templates/locked_macro_dmft_skeleton.py").read_text()
S, N, M = 8, 11, 17
Q, R = 64, 12
DT = torch.float64


def sample_checkpoint(spec, seed):
    """Inject one population at the update boundary and use the real Step11 checkpoint."""
    module = types.ModuleType("ngq_width")
    source = TEMPLATE.replace("\nS = 128\n", f"\nS = {S}\n")
    exec(_bind_skeleton_constants(source, spec), module.__dict__)
    names, roles = module.active_movable_sectors()
    tables = {
        "phi": module.build_highdim_feature_table("G", "phi", N, table_seed=seed),
        "psi": module.build_highdim_feature_table("G", "psi", M, table_seed=seed),
    }
    generator = torch.Generator().manual_seed(seed)
    z = 0.03 * torch.randn((Q, len(names) * S + 1), generator=generator, dtype=DT)
    z[0, :S] *= 40
    z[1, -1] = 5.0
    # The runner accepts one nominal width. Supply the two already normalized
    # feature tables here so that the actual Gram and checkpoint paths see N != M.
    with patch.object(module, "build_highdim_feature_table",
                      side_effect=lambda kind, role, *args, **kwargs: tables[role]), \
         patch.object(module, "_ngq_functional_pushforward_step",
                      side_effect=lambda **kw: (kw["s_q"], z, 0.75, 0.125)), \
         patch.object(module, "evaluate_policy_returns_macro_torch", return_value=0.0):
        result = module.run_macro_dmft_condition(
            env_name="E1", feat_kind="G", N_dim=N, R_traj=R, Q_particles=Q,
            T_horizon=1, batch_B=1, gamma=0.95, delta_m=0.3,
            sigma_pi=0.8, sigma_mu=1.0, eta_w=0.1, eta_pi=0.05,
            seed=seed, device_str="cpu",
        )
    _, _, weights = module._cramer_quenched_functional_moments(z, R, True, result["K_phi"])
    basis = torch.block_diag(*(tables[role] for role in roles))
    return result["checkpoints"][1], z, weights, basis, result["K_phi"], result["K_psi"]


class TestNgqWidth(unittest.TestCase):
    def test_all_18_weighted_covariances_and_checkpoint_errors(self):
        covered = []
        for number in range(199, 265):
            spec = CATALOG.get(f"V{number:04d}")
            if not spec.has_emphatic_trace:
                continue
            covered.append(spec.config_id)
            with self.subTest(config=spec.config_id), patch.object(runner, "S", S):
                ck, z, w, basis, k_phi, k_psi = sample_checkpoint(spec, seed=number)
                c = z[:, :-1]
                critic_norm = torch.linalg.norm(c[:, :S] @ basis[:S, :N], dim=1)
                trace = z[:, -1].abs()
                level = max(0.95, 1 - math.log(2) / R)

                def excess(v):
                    return (v / torch.quantile(v, level) - 1.0).clamp_min(0.0)

                raw = (1 + excess(critic_norm).square() + excess(trace).square()).reciprocal()
                torch.testing.assert_close(w, raw / raw.sum())
                self.assertLess(w.min().item(), 0.1 * w.max().item())
                self.assertEqual(basis.shape[1], N + M * (2 + int(spec.has_learned_eta)))
                # torch.cov with analytic weights implements the independent
                # Bessel reference with denominator 1 - sum(w**2).
                vc = torch.cov(c.T, aweights=w)
                xi = math.sqrt(N) * (c - w @ c)
                p = torch.cov(xi.T, aweights=w)
                torch.testing.assert_close(ck["Vc"], vc)
                torch.testing.assert_close(p / N, vc)
                # Add deterministic policy and learned-sector offsets before
                # centering the physical variables, including the critic's
                # constant feature as an independent scalar variance check.
                x = c @ basis
                x[:, N] += 0.125
                x[:, N + M] += 0.75 * 0.3
                if spec.has_learned_eta:
                    x[:, N + 2 * M] += 1.0
                fields = x @ basis.T
                phys = torch.cov(x.T, aweights=w)
                vu = torch.cov(fields.T, aweights=w)
                torch.testing.assert_close(basis.T @ ck["Vc"] @ basis, phys)
                torch.testing.assert_close(ck["Vu"], vu)
                torch.testing.assert_close(phys[0, 0], vc[:S, :S].sum())

                # Compare the weighted macro observation to unweighted draws.
                # Compute the references directly in parameter and field space.
                mic = dict(ck, cbar=c.mean(0), ubar=c.mean(0) @ basis @ basis.T,
                           Vc=torch.cov(c.T), Vu=torch.cov(fields.T))
                for matched, target, observed in (
                    (True, torch.cov(x.T), phys), (False, mic["Vu"], vu),
                ):
                    stats = runner._checkpoint_metrics(mic, ck, 0.3, matched, k_phi, k_psi)
                    num = torch.linalg.norm(target - observed).item()
                    den = torch.linalg.norm(target).item()
                    self.assertAlmostEqual(stats["noise_difference"], num, places=10)
                    self.assertAlmostEqual(stats["noise_reference"], den, places=10)
                    self.assertAlmostEqual(stats["noise_frob_err_pct"], 100 * num / den, places=9)
                    row, col = (N, M) if matched else (S, S)
                    cross = (observed - target)[:row, row:row + col]
                    block = stats["covariance_block_frobenius"]["w/theta_pi"]
                    self.assertAlmostEqual(block["difference"], torch.linalg.norm(cross).item(), places=10)
        self.assertEqual(len(covered), 18)

    def test_inject_scaled_covariance_into_physical_metrics(self):
        ck, _, _, basis, k_phi, k_psi = sample_checkpoint(CATALOG.get("V0232"), seed=232)
        with patch.object(runner, "S", S):
            for matched, key in ((True, "Vc"), (False, "Vu")):
                # Only the chosen arm is corrupted, since a common factor
                # on both arms can cancel in a relative error.
                bad = dict(ck)
                bad[key] = N * ck[key]
                stats = runner._checkpoint_metrics(ck, bad, 0.3, matched, k_phi, k_psi)
                self.assertAlmostEqual(stats["noise_frob_err_pct"], 100 * (N - 1), places=9)
            mixed = ck["Vc"][:S, S:2 * S]
            physical = basis[:S, :N].T @ mixed @ basis[S:2 * S, N:N + M]
            norm = runner._matrix_norm(N * mixed, k_phi, k_psi)
            self.assertGreater(physical.norm().item(), 0.0)
            self.assertAlmostEqual(norm**2, N**2 * physical.square().sum().item(), places=10)
