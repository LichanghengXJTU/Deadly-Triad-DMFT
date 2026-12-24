"""Regression tests for paired windows, physical norms, failure events and J_1000."""

import copy
import math
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

import torch
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import render_all_conditions_atlas as atlas
from scripts.summarize_all_conditions import window_info
from src.templates import locked_micro_mc_skeleton as micro
from src.templates import remote_grid_runner as runner


class ComparisonProtocolTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cells, _, _ = runner.expand_grid_cells(yaml.safe_load((ROOT / "configs/deadly_triad_grid.yaml").read_text()))
        assert len(cells) == 104
        cls.cell = dict(cells[0], N_dim=32, R_traj=128, batch_B=10, T_horizon=40)
        cls.cfg = dict(CONFIG_ID="V0210", BEHAVIOR_MODE="D", SOLVER_MODE="TD",
                       KC_MODE="exact", KA_MODE="learned", OBJECTIVE_MODE="J", SAMPLING_MODE="I")
        with patch.multiple(micro, **cls.cfg), patch.object(runner, "_MICRO_MOD", micro):
            cls.mic = runner._exec_micro_cell(0, cls.cell, 123, "cpu")
        cls.mic["empirical_breakdown_t"] = None
        cls.mac = dict(cls.mic, theoretical_T_max=None, macro_pole_cross_t=None,
                       theory_c2=dict(innate_gauss_pole=False, c2_satisfied_at_origin=True,
                                      D_2=1.2, v_crit=0.6, M2_mellin=0.9))

    def evaluate(self, mic, mac):
        with patch.multiple(micro, **self.cfg), patch.object(runner, "_MACRO_MOD", micro):
            return runner._evaluate_cell_pair(self.cell, mic, mac, 0.0)

    def test_empty_window_never_uses_first_batch_or_initialization(self):
        for cutoff in (0.0, 9.9999):
            row, entry = self.evaluate(self.mic, dict(self.mac, theoretical_T_max=cutoff))
            self.assertEqual(row["valid_checkpoint_count"], 0)
            self.assertEqual(row["valid_return_count"], 0)
            self.assertEqual(entry["checkpoint_diagnostics"][0]["t"], 10)
            self.assertTrue(all(not d["in_window"] for d in entry["checkpoint_diagnostics"]))
            for key in ("pre_Tmax_dyn_l2_err_pct", "pre_Tmax_noise_frob_err_pct", "return_pi_curve_l2_err_pct",
                        "w_norm_curve_l2_err_pct", "final_return_n", "valid_window_norm_order_ratio"):
                self.assertIsNone(row[key], key)
            self.assertEqual(atlas._footer(row).count("n/a"), 3)
        row, _ = self.evaluate(self.mic, dict(self.mac, theoretical_T_max=10.0))
        self.assertEqual((row["valid_checkpoint_count"], row["final_return_n"]), (1, 1))
        self.assertEqual(row["pre_Tmax_dyn_l2_err_pct"], 0.0)

    def test_censor_event_batch_without_relabeling_half_split_as_pole(self):
        for field, expected in (("empirical_breakdown_t", "micro_half_split"),
                                ("numerical_overflow_t", "micro_numerical_failure"),
                                ("macro_pole_cross_t", "gaussian_pole"),
                                ("split_unstable_t", "macro_half_split")):
            mic, mac = self.mic.copy(), self.mac.copy()
            (mic if expected.startswith("micro") else mac)[field] = 10
            row, _ = self.evaluate(mic, mac)
            self.assertEqual(row["valid_window_end_t"], 0)
            self.assertEqual(row["valid_window_reason"], expected)
            self.assertEqual(window_info(row)[2], 0)
            self.assertIsNone(row["final_return_n"])
        self.assertEqual(window_info(dict(batch_B=10, theoretical_T_max=10, empirical_mc_breakdown_t=10))[0], "split")

    def test_no_one_sided_or_out_of_time_comparison(self):
        mac = copy.deepcopy(self.mac)
        mac["curve"][1]["t"] += 1
        with self.assertRaises(ValueError):
            self.evaluate(self.mic, mac)
        mac = copy.deepcopy(self.mac)
        del mac["checkpoints"][1]
        with self.assertRaises(ValueError):
            self.evaluate(self.mic, mac)
        mac = copy.deepcopy(self.mac)
        mac["checkpoints"][1]["sector_names"] = ("w", "theta_pi")
        with self.assertRaises(ValueError):
            self.evaluate(self.mic, mac)
        with self.assertRaises(ValueError):
            self.evaluate(self.mic, dict(self.mac, return_protocol="other"))

    def test_incomplete_horizon_has_no_full_horizon_error(self):
        mic = dict(self.mic, curve=self.mic["curve"][:2], numerical_overflow_t=20,
                   checkpoints={k: v for k, v in self.mic["checkpoints"].items() if k <= 1})
        row, _ = self.evaluate(mic, self.mac)
        self.assertEqual(row["valid_checkpoint_count"], 1)
        self.assertEqual(row["final_return_n"], 1)
        self.assertIsNone(row["full_T1000_dyn_l2_err_pct"])
        self.assertIsNone(row["full_T1000_noise_frob_err_pct"])

    def test_affine_offsets_and_all_covariance_blocks_against_explicit_parameters(self):
        mic = self.mic["checkpoints"][1]
        mac = copy.deepcopy(mic)
        mac["alpha_pi_e0"] += 0.015
        mac["alpha_mu"] -= 0.1
        mac["cbar"][4] += 0.02
        mac["Vc"] *= 1.25
        dm = self.cell["delta_m"]
        stats = runner._checkpoint_metrics(mic, mac, dm, True, self.mic["K_phi"], self.mic["K_psi"])
        basis = torch.block_diag(*(micro.build_highdim_feature_table("G", role, 32)
                                  for role in mic["sector_gram_roles"]))

        def explicit(ck):
            x = ck["cbar"] @ basis
            x[32] += ck["alpha_pi_e0"]
            x[64] += ck["alpha_mu"] * dm
            x[96] += 1.0
            return x

        x, y = explicit(mic), explicit(mac)
        p = basis.T @ mic["Vc"] @ basis
        self.assertAlmostEqual(float(x.norm()), stats["dyn_reference"], places=12)
        self.assertAlmostEqual(float((x - y).norm()), stats["dyn_difference"], places=12)
        self.assertAlmostEqual(float(p.norm()), stats["noise_reference"], places=12)
        self.assertAlmostEqual(float(p.trace().sqrt() / x.norm()) * 100, stats["micro_spread_pct"], places=11)
        self.assertAlmostEqual(stats["noise_frob_err_pct"], 25.0)
        blocks = stats["covariance_block_frobenius"]
        self.assertEqual(len(blocks), 16)
        self.assertAlmostEqual(float(p[32:64, 96:].norm()), blocks["theta_pi/eta"]["micro"], places=12)
        self.assertAlmostEqual(math.hypot(*(b["difference"] for b in blocks.values())), stats["noise_difference"])

    def test_failed_trace_and_behavior_are_detected_without_removing_trajectories(self):
        for block in ("trace", "theta_mu"):
            values = torch.ones(7, 4, dtype=torch.float64)
            values[2, 0] = math.nan
            values[5, 2] = math.inf
            failure = micro._failure({"w": torch.zeros_like(values), block: values})
            self.assertEqual((failure["block"], failure["count"], failure["first_trajectory"]), (block, 2, 2))
        old = micro.microscopic_batch_step_gpu

        def corrupt_trace(**kwargs):
            result = old(**kwargs)
            result[-1][2] = math.inf
            return result

        config = dict(self.cfg, CONFIG_ID="V0218", SAMPLING_MODE="M", KC_MODE="unit", KA_MODE="trace")
        with patch.multiple(micro, **config), patch.object(runner, "_MICRO_MOD", micro), \
             patch.object(micro, "microscopic_batch_step_gpu", corrupt_trace):
            mic = runner._exec_micro_cell(0, self.cell, 123, "cpu")
        self.assertEqual(mic["numerical_overflow_t"], 10)
        self.assertEqual(mic["failure"]["block"], "trace")
        self.assertEqual(mic["failure"]["first_trajectory"], 2)
        self.assertEqual(list(mic["checkpoints"]), [0])
        self.assertIsNone(mic["empirical_breakdown_t"])

    def test_largest_trace_contributor_by_sector(self):
        v = torch.zeros(10, 256, dtype=torch.float64)
        v[6, 0] = 1e150
        v[7, 128] = 2e150
        data = micro._split_dominance(v - v.mean(dim=0), torch.eye(256, dtype=v.dtype), ("theta_pi", "eta"), 4, 20)
        blocks = data["blocks"]
        self.assertEqual(blocks["theta_pi"]["trajectory_index"], 6)
        self.assertEqual(blocks["eta"]["trajectory_index"], 7)
        self.assertEqual(blocks["joint"]["trajectory_index"], 7)
        self.assertAlmostEqual(blocks["eta"]["share_pct"], 90.0)

    def test_large_finite_opposed_policy_means(self):
        table = micro.build_highdim_feature_table("G", "psi", 10000)
        gram = table @ table.T
        unit = torch.zeros(micro.S, dtype=gram.dtype)
        unit[0], unit[-1] = 1.0, -1.0
        unit /= (unit @ table).norm()
        mac, mic = 1.335e154 * unit, -1e152 * unit
        self.assertTrue(torch.isfinite(mac @ gram @ mac))
        self.assertTrue(torch.isfinite((mic @ gram @ mic) * 10000))
        # The difference is representable, even though its square is not.
        delta = mac - mic
        self.assertFalse(torch.isfinite(delta @ gram @ delta))
        expected = math.hypot(*((delta @ table).tolist()))
        self.assertAlmostEqual(runner._state_norm(delta, [0.0], [gram]) / expected, 1.0, places=13)
        self.assertAlmostEqual(runner._state_norm(unit * 1e200, [0.0], [gram]) / 1e200, 1.0, places=13)
        with self.assertRaises(FloatingPointError):
            runner._state_norm(delta, [0.0], [-gram])
        with self.assertRaises(FloatingPointError):
            runner._state_norm(delta * math.inf, [0.0], [gram])

    def test_stabilized_norm_ratio_at_fp64_limit(self):
        hi, lo = 1.797e308, 1.70e308
        eps = 0.05 * lo
        self.assertTrue(math.isinf(hi + eps))
        self.assertAlmostEqual(runner._norm_ratio(hi, lo, eps), (hi / lo + 0.05) / 1.05)
        with self.assertRaises(FloatingPointError):
            runner._norm_ratio(1.e308, 0., 0.1)
        self.assertEqual(runner._norm_ratio(3., 2., .1), 3.1 / 2.1)

    def test_large_covariance_and_undefined_denominator(self):
        x = torch.full((4, 4), 1e200, dtype=torch.float64)
        self.assertAlmostEqual(runner._matrix_norm(x) / 1e200, 4.0)
        self.assertEqual(micro._split_discrepancy(x, x), 50.0)
        self.assertIsNone(micro._split_discrepancy(x, x * 0.0))
        self.assertIsNone(runner._relative_pct(0.1, 0.0))
        with self.assertRaises(FloatingPointError):
            runner._matrix_norm(x * math.inf)

    def test_finite_returns_cover_all_policies_and_match_bellman_reference(self):
        policies = torch.randn((5, 128), dtype=torch.float64, generator=torch.Generator().manual_seed(2026))
        for idx, name in enumerate(micro.ENV_NAMES):
            env = micro.build_env_model(name, 0.9, 0.3, 0.85, 1.0, torch.device("cpu"))
            actual = micro._policy_values_gpu(env, idx, policies, 0.85, 0.995, max_eval_policies=2)
            gate = torch.special.ndtr((policies * env["direction"] + env["bias"]) / math.sqrt(1 + 0.85**2))
            p = env["P0"] + gate.unsqueeze(-1) * env["P_diff"]
            reward = p @ env["rewards"] if idx else (
                torch.exp(-0.5 * (policies - env["states"]).square() / (1 + 0.85**2)) / math.sqrt(1 + 0.85**2))
            ref = torch.zeros_like(reward)
            for _ in range(1000):
                ref = reward + 0.995 * torch.bmm(p, ref.unsqueeze(-1)).squeeze(-1)
            torch.testing.assert_close(actual, ref.mean(dim=1), atol=1e-10, rtol=1e-12)
        snapshot = self.mic["sampled_target_return"]
        self.assertEqual(snapshot["trajectories"], 128)
        self.assertEqual(snapshot["n"], 4)
        self.assertAlmostEqual(snapshot["exact_mean"], self.mic["curve"][-1]["return_pi"])
        self.assertLess(abs(snapshot["mean_residual"]), 6 * snapshot["residual_standard_error"])


if __name__ == "__main__":
    unittest.main()
