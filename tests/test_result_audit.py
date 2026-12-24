"""Post-run evidence tests using reduced CPU runs and isolated synthetic fixtures."""

import copy
import gzip
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout, redirect_stderr
from pathlib import Path
from unittest.mock import patch

import torch
import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.config_catalog import ConfigCatalog
from templates import locked_macro_dmft_skeleton as macro
from templates import locked_micro_mc_skeleton as micro
from templates import remote_grid_runner as runner
from validators.result_audit import _audit_cell, audit_results, render_comparison_report


CID = "V0210"
CONFIG = dict(CONFIG_ID=CID, BEHAVIOR_MODE="D", SOLVER_MODE="TD",
              KC_MODE="exact", KA_MODE="learned", OBJECTIVE_MODE="J", SAMPLING_MODE="I")
GRID = yaml.safe_load((ROOT / "configs/deadly_triad_grid.yaml").read_text())


class ResultAuditTests(unittest.TestCase):
    def test_iid_ties_follow_the_strict_cuda_cdf(self):
        cdf = torch.arange(1, 129, dtype=torch.float64) / 128
        draws = torch.tensor([0, 1 / 128 - 1.e-16, 1 / 128, 0.5, 127 / 128, 1.], dtype=torch.float64)
        for mod in (micro, macro):
            for law in (cdf, cdf.expand(len(draws), -1)):
                self.assertEqual(mod.sample_iid_states_gpu(law, draws).tolist(), [0, 0, 1, 64, 127, 127])

    def test_trace_moment_requires_a_trace(self):
        initial = dict(D_2=1.36, M2_mellin=0.8)
        trajectory = {"curve": [{"t": 0, "tracked_log_m2": -0.25}, {"t": 10, "tracked_log_m2": 0.1}]}
        with patch.object(runner, "_MACRO_MOD", macro), patch.multiple(macro, **CONFIG):
            self.assertEqual(runner._compute_dynamic_m2_crossing(initial, trajectory), (None, None))
            with patch.object(macro, "KA_MODE", "trace"):
                peak, onset = runner._compute_dynamic_m2_crossing(initial, trajectory)
                self.assertAlmostEqual(peak, 1.1051709180756477)
                self.assertEqual(onset, 10)

    def test_contrast_controls_and_labels(self):
        cells, _, lines = runner.expand_grid_cells(GRID)
        by_id = {c["cell_id"]: c for c in cells}
        contrasts = {line["line_id"][:4]: line for line in lines}
        for key in ("CL06", "CL15"):
            self.assertIn("trace reference", contrasts[key]["title"])
            self.assertIn("0.9345", contrasts[key]["title"])
        for key in ("CL07", "CL09"):
            self.assertEqual(contrasts[key]["primary_observable"], "max_gap_var")
        compared = [by_id[cid] for cid in contrasts["CL16"]["cell_ids"]]
        self.assertEqual([c["N_dim"] for c in compared], [16, 128])
        self.assertIn("S1_EF_E3p_H", by_id)
        for key in ("env", "feature", "gamma", "sigma_mu", "sigma_pi", "eta_w", "eta_pi",
                    "eta_f", "eta_y", "eta_mu_track", "delta_m", "batch_B", "macro_kernel_mode"):
            self.assertEqual(len({c[key] for c in compared}), 1, key)

    def test_allocator_limit_and_oom(self):
        with patch.object(torch.cuda, "is_available", return_value=True), \
             patch.object(torch.cuda, "set_per_process_memory_fraction") as setter:
            self.assertEqual(runner._configure_cuda_allocator(0.82, 1), 0.82)
            setter.assert_called_once_with(0.82, device=0)
            self.assertEqual(runner._configure_cuda_allocator(0.7, 2), 0.35)
            setter.side_effect = RuntimeError("CUDA out of memory")
            with self.assertRaises(RuntimeError):
                runner._configure_cuda_allocator(0.82, 1)
            setter.side_effect = NotImplementedError()
            with redirect_stderr(io.StringIO()):
                self.assertIsNone(runner._configure_cuda_allocator(0.82, 1))
            with self.assertRaises(ValueError):
                runner._configure_cuda_allocator(1.1, 1)

    def test_real_micro_macro_audit_and_mutations(self):
        spec = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv").get(CID)
        cell = dict(runner.expand_grid_cells(GRID)[0][0], N_dim=32, R_traj=128,
                    batch_B=2, T_horizon=4, Q_particles=512)
        with patch.multiple(macro, DMFT_ROUTE=spec.dmft_route, **CONFIG), patch.multiple(micro, **CONFIG), \
             patch.multiple(runner, _MICRO_MOD=micro, _MACRO_MOD=macro):
            mi, ma, elapsed = runner._exec_full_cell(0, cell, 132, "cpu")
            row, entry = runner._evaluate_cell_pair(cell, mi, ma, elapsed)
            report = _audit_cell(entry, row, cell, spec)
            self.assertGreater(report["noise_pct"], 10)
            self.assertNotIn("reasons", report)
            self.assertEqual(report["valid_checkpoint_count"], 2)
            json.dumps(report, allow_nan=False)
            for key, value in (("pre_Tmax_dyn_l2_err_pct", 900), ("final_return_n", 0),
                               ("valid_checkpoint_count", 0), ("max_mc_half_split_cov_pct", 0),
                               ("max_dynamic_M2", 1), ("kesten_kappa", 1), ("pareto_p_pole", 2),
                               ("regime_category", "HIGH_N_GLOBAL_C2"),
                               ("valid_window_reason", "truncated"), ("metric_space", "field")):
                with self.subTest(key=key), self.assertRaises(ValueError):
                    _audit_cell(entry, dict(row, **{key: value}), cell, spec)
            bad = copy.deepcopy(entry)
            bad["checkpoint_diagnostics"][0]["covariance_block_frobenius"]["theta_pi/eta"]["micro"] += 1
            with self.assertRaisesRegex(ValueError, "noise_reference"):
                _audit_cell(bad, row, cell, spec)
            for block, reason in (("theta_pi/eta", "transpose"), ("eta/eta", "triangle")):
                bad = copy.deepcopy(entry)
                bad["checkpoint_diagnostics"][0]["covariance_block_frobenius"][block]["macro"] += 1000
                with self.assertRaisesRegex(ValueError, reason):
                    _audit_cell(bad, row, cell, spec)
            bad = copy.deepcopy(entry)
            del bad["checkpoint_diagnostics"][0]
            with self.assertRaisesRegex(ValueError, "common checkpoints"):
                _audit_cell(bad, row, cell, spec)
            bad = copy.deepcopy(entry)
            bad["macro_dmft_curve"][1]["t"] += 2
            with self.assertRaisesRegex(ValueError, "misaligned"):
                _audit_cell(bad, row, cell, spec)

    def test_markov_psd_corrections_are_reported_with_original_times(self):
        spec = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv").get("V0215")
        cfg = dict(CONFIG, CONFIG_ID=spec.config_id, SAMPLING_MODE="M", KC_MODE="unit", KA_MODE="unit")
        cell = dict(runner.expand_grid_cells(GRID)[0][0], N_dim=32, R_traj=128, batch_B=2,
                    T_horizon=4, Q_particles=512)
        with patch.multiple(macro, DMFT_ROUTE=spec.dmft_route, **cfg), patch.multiple(micro, **cfg), \
             patch.multiple(runner, _MICRO_MOD=micro, _MACRO_MOD=macro):
            mi, ma, elapsed = runner._exec_full_cell(0, cell, 132, "cpu")
            row, entry = runner._evaluate_cell_pair(cell, mi, ma, elapsed)
        psd = entry["markov_psd_audit"]
        self.assertEqual(psd, ma["markov_psd_audit"])
        _audit_cell(entry, row, cell, spec)
        event = dict(n=1, t=2, relative_pct=0.000001)
        stats = dict(batches=1, component_count=1, raw_min_eigenvalue=-1.e-10,
                     worst_component=dict(event, phase=1, state_index=127, mass=0.01,
                                          raw_min_eigenvalue=-1.e-10), worst_total=event)
        psd.update(before_refinement=copy.deepcopy(stats), applied=stats)
        report = _audit_cell(entry, row, cell, spec)
        self.assertEqual(report["markov_psd_audit"]["applied"]["batches"], 1)
        self.assertEqual(report["markov_psd_audit"], psd)
        event["t"] = 3
        with self.assertRaisesRegex(ValueError, "misaligned PSD event"):
            _audit_cell(entry, row, cell, spec)

    @staticmethod
    def synthetic_arms(index, cell, seed, device):
        # One state per sector. Only the serializer and reader are under test here.
        b = cell["batch_B"]
        steps = cell["T_horizon"] // b
        theory = macro.compute_theoretical_c2_and_tmax(
            cell["gamma"], cell["delta_m"], cell["sigma_pi"], cell["sigma_mu"], cell["R_traj"])
        innate = theory["innate_gauss_pole"]
        curve = []
        for n in range(steps + 1):
            ev = n in (0, 1, steps) or n % max(1, steps // 20) == 0
            curve.append(dict(n=n, t=n*b, w_norm=1.0, w_rms=1.0, theta_norm=1.0, theta_rms=1.0,
                              eta_norm=1.0, mu_norm=1.0, exact_norm=1.0, max_vs=0.0, max_gap_var=0.0,
                              max_cond_gap_var=0.0, half_split_cov_discrepancy_pct=0.0 if n else None,
                              return_evaluated=ev, return_pi=1.0 if ev else None, return_mu=1.0 if ev else None))
        sectors = ["w", "theta_pi", "theta_mu", "eta"]
        ck = dict(sector_names=sectors, sector_gram_roles=["phi", "psi", "psi", "psi"],
                  alpha_pi_e0=0.0, alpha_mu=1.0, cbar=torch.ones(4), ubar=torch.ones(4),
                  Vc=torch.eye(4), Vu=torch.eye(4))
        cks = dict.fromkeys({0, 1, steps//4, steps//2, 3*steps//4, steps}, ck)
        arm = {k: cell[k] for k in ("T_horizon", "N_dim", "R_traj", "batch_B", "env", "feature")}
        arm.update(config_id=CID, active_movable_sectors=sectors, K_phi=torch.ones(1, 1), K_psi=torch.ones(1, 1),
                   return_protocol="J1000_uniform_gamma_0.995", curve=curve, checkpoints=cks)
        sample = dict(n=steps, t=steps*b, trajectories=cell["R_traj"], sample_mean=1.0, exact_mean=1.0,
                      seed=seed + index*131 + 2000003, residual_standard_error=0.1, mean_residual=0.0)
        mi = dict(arm, empirical_breakdown_t=None, sampled_target_return=sample, explicit_10k_span_residual=0.0)
        ma = dict(arm, solver_backend="CLOSED_GAUSSIAN_10_STEP", theory_c2=theory,
                  Q_particles=None, Q_particles_requested=cell["Q_particles"],
                  gaussian_state_nodes=1, gaussian_norm_nodes=1, gaussian_return_nodes=1,
                  theoretical_T_max=theory["theoretical_T_max"], macro_pole_cross_t=0 if innate else None)
        if innate:
            ma.update(curve=curve[:1], checkpoints={0: ck})
        elif cell["cell_id"] == "S7_RNK_06_E3p_H_N16":
            ma.update(curve=[dict(p, w_norm=1.55) for p in curve])
        return mi, ma

    def test_window_groups_are_independent_of_plot_labels(self):
        row = dict(regime_category="LOW_DIM_FINITE_N", theoretical_T_max=None, c2_satisfied_at_origin=True,
                   dynamic_c2_cross_t=None, macro_pole_cross_t=None)
        self.assertFalse(runner.has_finite_window_or_pole(row))
        for key, value in (("theoretical_T_max", 0), ("theoretical_T_max", 5),
                           ("c2_satisfied_at_origin", False), ("dynamic_c2_cross_t", 7),
                           ("macro_pole_cross_t", 0)):
            self.assertTrue(runner.has_finite_window_or_pole(dict(row, **{key: value})))

    def test_104_cell_round_trip_in_temporary_directory(self):
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            out = work / "results"
            runner_path = work / "remote_grid_runner.py"
            for path in (runner_path, work / "micro_mc_impl.py", work / "macro_dmft_impl.py"):
                path.write_text("# synthetic test fixture\n")
            grid_file = work / "deadly_triad_grid.json"
            grid_file.write_text(json.dumps(GRID))
            argv = [str(runner_path), "--grid-json", str(grid_file), "--config-id", CID,
                    "--out-dir", str(out), "--defer-plots"]
            # Mock the GPU API. No real result locations, jobs or remote services are used.
            with patch.object(sys, "argv", argv), redirect_stdout(io.StringIO()), \
                 patch.object(runner.signal, "signal"), patch.multiple(macro, **CONFIG), \
                 patch.multiple(runner, __file__=str(runner_path), S=1, _MACRO_MOD=macro,
                                _exec_micro_cell=lambda *a: self.synthetic_arms(*a)[0],
                                _exec_macro_cell=lambda *a: self.synthetic_arms(*a)[1]), \
                 patch.multiple(torch.cuda, is_available=lambda: True, get_device_name=lambda _: "mock device",
                                set_per_process_memory_fraction=lambda *a, **kw: None, max_memory_allocated=lambda _: 1), \
                 patch.object(torch.version, "cuda", "mock runtime"):
                runner.main()
            report = audit_results(CID, out, GRID)
            self.assertEqual((report["conditions"], report["empty_windows"]), (104, 2))
            self.assertEqual(len(report["condition_records"]), 104)
            self.assertNotIn("review_required", report)
            self.assertNotIn("review_items", report)
            summary = out / f"{CID}_master_compute_summary.json"
            original = summary.read_bytes()
            obj = json.loads(original)
            agg = obj["aggregate_metrics"]
            self.assertFalse(any("30kx30k" in k for k in agg))
            self.assertEqual(agg["global_valid_window_max_norm_order_ratio"], 1.5)
            self.assertEqual(agg["c2_satisfied_max_norm_order_ratio"], 1.0)
            rendered = render_comparison_report(obj, report)
            self.assertEqual(rendered.count("| `S"), 104)
            self.assertNotIn("manual inspection", rendered)
            self.assertIn("2 have none", rendered)
            self.assertIn("S1 uses 0.2.", rendered)
            self.assertIn("| delta_m |", rendered)
            self.assertIn("innate pole | n/a | n/a | n/a | n/a | n/a | n/a", rendered)
            self.assertNotIn("None", rendered)
            self.assertNotIn("10000 particles", rendered)
            agg["quenched_post_pole_median_field_dyn_err_pct"] = 0.0
            summary.write_text(json.dumps(obj))
            with self.assertRaisesRegex(ValueError, "mislabeled"):
                audit_results(CID, out, GRID)
            del agg["quenched_post_pole_median_field_dyn_err_pct"]
            agg["c2_violated_or_finite_Tmax_cells_count"] += 1
            summary.write_text(json.dumps(obj))
            with self.assertRaisesRegex(ValueError, "finite window or pole count"):
                audit_results(CID, out, GRID)
            agg["c2_violated_or_finite_Tmax_cells_count"] -= 1
            obj["aggregate_metrics"]["c2_satisfied_median_dyn_l2_err_pct"] += 10
            summary.write_text(json.dumps(obj))
            with self.assertRaisesRegex(ValueError, "c2_satisfied_median"):
                audit_results(CID, out, GRID)
            summary.write_bytes(original)
            table = out / f"{CID}_grid_all_conditions_metrics.csv"
            content = table.read_text()
            table.write_text(content.replace("S1_EF_E1_G", "S1_EF_E1_K"))
            with self.assertRaisesRegex(ValueError, "legacy CSV alias"):
                audit_results(CID, out, GRID)
            (out / f"{CID}_grid_28conditions_metrics.csv").unlink()
            with self.assertRaisesRegex(ValueError, "IDs or order"):
                audit_results(CID, out, GRID)
            table.write_text(content)
            data = out / f"{CID}_macro_micro_averaged_curves.json.gz"
            with gzip.open(data, "wt") as archive:
                archive.write('{"dup": 0, "dup": 1}')
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                audit_results(CID, out, GRID)


if __name__ == "__main__":
    unittest.main()
