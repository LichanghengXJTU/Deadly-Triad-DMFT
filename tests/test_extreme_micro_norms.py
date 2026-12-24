"""FP64 reductions on finite microscopic charges with large physical norms."""
import math
import re
import sys
import types
import unittest
from pathlib import Path
from unittest.mock import Mock

import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from agents.agent_compute_codes import _bind_skeleton_constants
from core.config_catalog import ConfigCatalog
from validators.trace_observation import normalize_trace_observation


SOURCE = (ROOT / "src/templates/locked_micro_mc_skeleton.py").read_text()
CATALOG = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")


def solver(cid="V0256", original=False):
    spec = CATALOG.get(cid)
    src = _bind_skeleton_constants(SOURCE, spec)
    src = normalize_trace_observation(src, spec, "micro")
    if original:
        src = re.sub(r"(?ms)^ *# BEGIN_MICRO_NORM_RETRY\n.*?^ *# END_MICRO_NORM_RETRY\n", "", src)
    mod = types.ModuleType("micro_norm_probe")
    exec(compile(src, "micro_norm_probe", "exec"), vars(mod))
    return mod


def first_batch(mod, coordinates=()):
    original = mod.microscopic_batch_step_gpu

    def inject(**kwargs):
        result = original(**kwargs)
        for idx, (column, values) in enumerate(coordinates):
            row = result[0][idx]
            row.zero_()
            row[column:column + len(values)] = row.new_tensor(values)
        return result

    mod.microscopic_batch_step_gpu = inject
    return mod.run_micro_mc_condition(
        env_name="E1", feat_kind="G", N_dim=10000, R_traj=32, batch_B=10,
        T_horizon=10, gamma=.9, delta_m=.2, sigma_pi=.85, sigma_mu=1.,
        eta_w=.15, eta_pi=.08, seed=20261208, table_seed=0, device_str="cpu",
    )


class TestExtremeMicroNorms(unittest.TestCase):
    def test_finite_path_is_unchanged(self):
        for cid in ("V0199", "V0233", "V0256"):
            with self.subTest(cid=cid):
                old = first_batch(solver(cid, original=True))
                m = solver(cid)
                m._retry_sector_norms = Mock(side_effect=AssertionError("unexpected retry"))
                current = first_batch(m)
                self.assertIsNone(current["failure"])
                self.assertEqual(old["curve"], current["curve"])
                for n in old["checkpoints"]:
                    for name in ("Vc", "Vu", "cbar", "ubar"):
                        self.assertTrue(torch.equal(old["checkpoints"][n][name],
                                                    current["checkpoints"][n][name]))

    def test_common_offset_at_last_checkpoint(self):
        charges = [(0, (2e154,))] * 32
        result = first_batch(solver("V0231"), charges)
        self.assertIsNone(result["failure"])
        expected = 2e154 * math.sqrt(result["K_phi"][0, 0].item())
        self.assertTrue(math.isinf(expected * expected))
        self.assertAlmostEqual(result["final_cbar_norm"] / expected, 1.0, places=14)

    def test_common_offset_larger_than_accumulator(self):
        m = solver("V0257")
        result = first_batch(m, [(0, (2.e307,))] * 32)
        self.assertIsNone(result["failure"])
        point = result["checkpoints"][1]
        self.assertEqual(point["cbar"][0].item(), 2.e307)
        self.assertEqual(point["Vc"][0].abs().max().item(), 0.)
        self.assertTrue(math.isfinite(result["final_cbar_norm"]))

    def test_split_retained_for_representable_norms(self):
        for first_invalid, charges in (
            ("w_norm", ((0, (1.2e154, .95e154)),)),
            ("w_rms", ((0, (.75e154,)), (1, (.75e154,)))),
        ):
            with self.subTest(first_invalid=first_invalid):
                old = first_batch(solver(original=True), charges)
                self.assertEqual(old["failure"]["block"], first_invalid)
                m = solver()
                current = first_batch(m, charges)
                self.assertIsNone(current["numerical_overflow_t"])
                self.assertEqual(current["empirical_breakdown_t"], 10)
                self.assertIn(1, current["checkpoints"])
                pt = current["curve"][-1]
                self.assertGreater(pt["half_split_cov_discrepancy_pct"], 50)
                phi = m.build_highdim_feature_table("G", "phi", 10000, table_seed=0, device="cpu")
                norms = [math.hypot(*(phi.new_tensor(values) @ phi[j:j + len(values)]).tolist())
                         for j, values in charges]
                self.assertAlmostEqual(pt["w_norm"] / (sum(norms) / 32), 1., places=12)
                self.assertAlmostEqual(pt["w_rms"] / (math.hypot(*norms) / math.sqrt(32)), 1., places=12)

    def test_scaled_unnormalized_covariance_and_gap(self):
        for sector, value, count in (("w", 2.e154, 1), ("w", 1.e154, 2), ("theta", 1.2e154, 1)):
            with self.subTest(sector=sector, count=count):
                m = solver()
                original = m.microscopic_batch_step_gpu

                def inject(**kw):
                    out = original(**kw)
                    chosen = out[1 if sector == "theta" else 0][:count]
                    chosen.zero_()
                    chosen[:, 0] = value
                    return out

                m.microscopic_batch_step_gpu = inject
                current = first_batch(m)
                self.assertIsNone(current["numerical_overflow_t"])
                self.assertEqual(current["empirical_breakdown_t"], 10)
                expected = value * (value * (count * (32 - count) / (32 * 31)))
                j = m.S if sector == "theta" else 0
                observed = float(current["checkpoints"][1]["Vc"][j, j])
                self.assertAlmostEqual(observed / expected, 1., places=12)
                if sector == "theta":
                    variance = expected * float(current["K_psi"][0].abs().max()) ** 2
                    for key in ("max_vs", "max_gap_var"):
                        self.assertAlmostEqual(current["curve"][-1][key] / variance, 1., places=12)

    def test_frozen_and_mixture_without_behavior_parameters(self):
        for cid in ("V0032", "V0098"):
            with self.subTest(cid=cid):
                current = first_batch(solver(cid), ((0, (1.2e154, .95e154)),))
                self.assertIsNone(current["failure"])
                self.assertNotIn("theta_mu", current["active_movable_sectors"])
                self.assertEqual(current["empirical_breakdown_t"], 10)
                self.assertTrue(math.isfinite(current["curve"][-1]["mu_norm"]))

    def test_trace_overflow_keeps_each_protocol(self):
        for cid in ("V0230", "V0255"):
            with self.subTest(cid=cid):
                m = solver(cid)
                original = m.microscopic_batch_step_gpu

                def inject(**kw):
                    out = original(**kw)
                    out[-1][0] = 1.e155
                    return out

                m.microscopic_batch_step_gpu = inject
                current = first_batch(m)
                self.assertIsNone(current["failure"])
                pt = current["curve"][-1]
                if m.SAMPLING_MODE == "T":
                    self.assertLess(pt["trace_rms"], 10.)
                    key = "terminal_trace_rms"
                else:
                    key = "trace_rms"
                self.assertAlmostEqual(pt[key] / (1.e155 / math.sqrt(32)), 1., places=12)

    def test_finite_rollout_and_terminal_means_after_sum_overflow(self):
        m = solver("V0253")
        original = m.microscopic_batch_step_gpu

        def inject(**kw):
            out = original(**kw)
            out[-1][:2] = 1.e308
            kw["trace_batch_rms"][:4] = 1.e308
            return out

        m.microscopic_batch_step_gpu = inject
        result = first_batch(m)
        self.assertIsNone(result["failure"])
        pt = result["curve"][-1]
        self.assertAlmostEqual(pt["terminal_trace_norm"] / 1.e308, 2 / 32)
        self.assertAlmostEqual(pt["trace_norm"] / 1.e308, 4 / 32)

    def test_scaled_offset_and_partial_retry(self):
        m = solver()
        charge = torch.tensor([[1.e154, 2.e154], [-3.e154, 1.e154]], dtype=torch.float64)
        # One fixed coordinate with feature one, plus two orthonormal features.
        root, _ = m._root_symmetric(torch.eye(2, dtype=torch.float64) + 1.)
        b = 1.e154
        norms = [math.hypot(b + x + y, x, y) for x, y in charge.tolist()]
        pt = {"theta_norm": float("inf"), "theta_rms": float("inf")}
        m._retry_sector_norms(pt, "theta", charge, root, b)
        self.assertAlmostEqual(pt["theta_norm"] / (sum(norms) / 2), 1., places=12)
        self.assertAlmostEqual(pt["theta_rms"] / (math.hypot(*norms) / math.sqrt(2)), 1., places=12)
        # An already finite mean must keep its original rounding.
        keep = math.nextafter(pt["theta_norm"], math.inf)
        pt.update(theta_norm=keep, theta_rms=float("inf"))
        m._retry_sector_norms(pt, "theta", charge, root, b)
        self.assertEqual(pt["theta_norm"], keep)
        self.assertTrue(math.isfinite(pt["theta_rms"]))

    def test_true_failures_are_still_excluded(self):
        for value, block in ((1.e165, "split_covariance"), (math.inf, "w")):
            with self.subTest(block=block):
                run = first_batch(solver(), ((0, (value,)),))
                self.assertEqual(run["failure"]["block"], block)
                self.assertEqual(run["numerical_overflow_t"], 10)
                self.assertIsNone(run["empirical_breakdown_t"])
                self.assertEqual(set(run["checkpoints"]), {0})
        mod = solver()
        pt = {"mu_norm": math.inf}
        charge = torch.tensor([[1.e308]], dtype=torch.float64)
        mod._retry_sector_norms(pt, "mu", charge, torch.full_like(charge, 2.))
        self.assertTrue(math.isinf(pt["mu_norm"]))


if __name__ == "__main__":
    unittest.main()
