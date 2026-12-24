"""FP64 sampled-residual regressions for tracking policies."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import torch
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.config_catalog import ConfigCatalog
from templates import locked_micro_mc_skeleton as micro
from templates.remote_grid_runner import expand_grid_cells
from validators.code_validator import _check_td_d_transition, _replay_td_d_cells
from validators.residual_alignment import stabilize_d_residual


DRAW = """def microscopic_batch_step_gpu(m_mu_s, m_pi_s, sigma_mu, xi):
    for _ in range(1):
        a = m_mu_s + sigma_mu * xi
        u_pi = a - m_pi_s
        def multiplier():
            return 1.
        rho = torch.exp(0.5 * (xi**2 - u_pi**2))
        return a, rho, multiplier() * rho * (a - m_pi_s)
"""


class ResidualAlignmentTests(unittest.TestCase):
    catalog = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")
    spec = catalog.get("V0203")

    def test_large_common_offset_preserves_noise_and_environment_action(self):
        xi = torch.tensor([-1.25, 0.375, 1.5], dtype=torch.float64)
        for name in ("microscopic_batch_step_gpu", "_ngq_functional_pushforward_step"):
            code = DRAW.replace("microscopic_batch_step_gpu", name)
            new = stabilize_d_residual(code, self.spec)
            self.assertEqual(stabilize_d_residual(new, self.spec), new)
            self.assertIn("a = m_mu_s + sigma_mu * xi", new)
            scope = {"torch": torch}
            exec(code, scope)
            old = scope[name]
            exec(new, scope)
            updated = scope[name]
            args = (1.e20, 1.e20, 1., xi)
            a, rho, score = updated(*args)
            self.assertEqual(torch.count_nonzero(old(*args)[2]), 0)
            self.assertTrue(torch.equal(a, old(*args)[0]))
            self.assertTrue(torch.equal(rho, torch.ones_like(xi)))
            self.assertTrue(torch.equal(score, xi))
            normal = (0.2, -0.3, 1., xi)
            torch.testing.assert_close(updated(*normal), old(*normal), atol=2.e-15, rtol=2.e-15)

    def test_leave_unrecognized_draws_and_other_behaviors_alone(self):
        other = self.catalog.get("V0001")
        self.assertNotEqual(other.behavior, "D")
        self.assertEqual(stabilize_d_residual(DRAW, other), DRAW)
        for source in (DRAW.replace("m_mu_s +", "m_pi_s +"),
                       DRAW.replace("u_pi =", "a = a.clamp(-5, 5)\n        u_pi ="),
                       DRAW.replace("sigma_mu * xi", "sigma_pi * xi"),
                       DRAW.replace("u_pi =", "a.clamp_(-1, 1)\n        u_pi ="),
                       "def missing_signature("):
            self.assertEqual(stabilize_d_residual(source, self.spec), source)

    def test_single_assignment_behavior_scale_alias(self):
        for rhs in ("sigma_mu", "float(sigma_mu)"):
            source = DRAW.replace("for _", f"sigma_mu_f = {rhs}\n    for _")
            source = source.replace("sigma_mu * xi", "sigma_mu_f * xi")
            stable = stabilize_d_residual(source, self.spec)
            self.assertEqual(stable.count("(m_mu_s - m_pi_s) + sigma_mu_f * xi"), 2)
            for changed in ("sigma_mu_f = sigma_pi", "sigma_mu_f += 0.1", "sigma_mu = 0.1"):
                overwritten = source.replace("for _", changed + "\n    for _")
                self.assertEqual(stabilize_d_residual(overwritten, self.spec), overwritten)

    def test_current_trace_and_learned_successor_on_stress_batches(self):
        cells = expand_grid_cells(yaml.safe_load((ROOT / "configs/deadly_triad_grid.yaml").read_text()))[0]
        subset = [next(c for c in cells if c["env"] == env) for env in micro.ENV_NAMES]
        with patch.multiple(micro, CONFIG_ID="V0234", OBJECTIVE_MODE="J", BEHAVIOR_MODE="D",
                            SOLVER_MODE="TD", SAMPLING_MODE="M", KC_MODE="trace", KA_MODE="learned"):
            limit = _check_td_d_transition(micro, "micro")
            self.assertEqual(limit["naive_zero_residuals"], limit["draws"])
            self.assertLess(limit["actor_max_abs_error"], 1.e-12)
            replay = _replay_td_d_cells(micro, subset)
            self.assertEqual(len(replay["opposite_tail_batches"]), 12)
            self.assertEqual(len(replay["fault_injections"]), 6)
            for record in replay["opposite_tail_batches"]:
                self.assertEqual(record["max_abs_error"]["actor"], 0)
                self.assertEqual(record["max_abs_error"]["critic"], 0)
                self.assertIn("follow-on trace", record["max_abs_error"])
                self.assertIn("learned", record["max_abs_error"])

    def test_counterexample_reports_shock_replay(self):
        good_step = micro.microscopic_batch_step_gpu

        def broken(**kwargs):
            outputs = good_step(**kwargs)
            if kwargs["Mpi_cur"].min() > 1.e19:
                outputs[1].zero_()
            return outputs

        with patch.multiple(micro, CONFIG_ID="V0203", OBJECTIVE_MODE="J", BEHAVIOR_MODE="D",
                            SOLVER_MODE="TD", SAMPLING_MODE="I", KC_MODE="fixed", KA_MODE="unit",
                            microscopic_batch_step_gpu=broken):
            with self.assertRaisesRegex(AssertionError, "common offset .* lost 96/96"):
                _check_td_d_transition(micro, "micro")
