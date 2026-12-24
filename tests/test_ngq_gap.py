"""C2 diagnostics on the carried-state and uniform-reset NGQ laws."""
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
from templates.locked_macro_dmft_skeleton import _ngq_retry_gap_tilt
from validators.trace_observation import normalize_trace_observation


class TestNgqGap(unittest.TestCase):
    def test_regular_results_are_bitwise_unchanged(self):
        for h in (.0956, 1., 1.2775, 1.96):
            for dims in ((11,), (11, 128)):
                gap = torch.randn(dims, dtype=torch.float64, generator=torch.Generator().manual_seed(6521))
                gap[0] = 1.e-155
                raw = gap.square() / h
                if gap.ndim == 2:
                    raw = torch.logsumexp(raw, dim=1) - math.log(128)
                self.assertTrue(torch.equal(_ngq_retry_gap_tilt(raw, gap, h), raw))

    def test_recovery_has_no_cap(self):
        gap = torch.tensor([1.32e154, -1.4e154, 1.e155], dtype=torch.float64)
        for h in (.95, 1., 1.2775, 1.96, 1.e100):
            direct = gap.square() / h
            out = _ngq_retry_gap_tilt(direct, gap, h)
            for x, value in zip(gap.tolist(), out.tolist()):
                self.assertTrue(math.isclose(value, (x / h) * x, rel_tol=1.e-14))

    def test_first_step_preserves_finite_split_and_real_failure(self):
        template = (ROOT / "src/templates/locked_macro_dmft_skeleton.py").read_text()
        catalog = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")
        for cid in ("V0232", "V0256"):
            spec = catalog.get(cid)
            m = types.ModuleType("ngq_gap")
            exec(normalize_trace_observation(_bind_skeleton_constants(template, spec), spec, "macro"), vars(m))
            push = m._ngq_functional_pushforward_step
            for gap in (1.4e154, 1.e155):
                def inject(**kw):
                    s, z, mu, pi = push(**kw)
                    # Keep all other particle paths. For T the selected state has
                    # the largest Gram diagonal and therefore the largest gap.
                    K = kw["K_psi"]
                    i = int(s[0]) if spec.sampling == "M" else int(K.diag().argmax())
                    z[0, m.S:3*m.S] = 0.
                    z[0, m.S+i] = gap / K[i, i]
                    return s, z, mu, pi

                with patch.object(m, "_ngq_functional_pushforward_step", side_effect=inject):
                    result = m.run_macro_dmft_condition(
                        env_name="E1", feat_kind="G", N_dim=10000, R_traj=10000,
                        T_horizon=10, batch_B=10, gamma=.9, delta_m=.2,
                        sigma_pi=.85, sigma_mu=1., eta_w=.15, eta_pi=.08,
                        Q_particles=256, seed=20761208, device_str="cpu",
                    )
                if gap > 2.e154:
                    self.assertEqual(result["numerical_overflow_t"], 10)
                else:
                    self.assertIsNone(result["numerical_overflow_t"])
                    self.assertEqual(result["split_unstable_t"], 10)
                    log_m2 = result["curve"][1]["tracked_log_m2"]
                    self.assertTrue(math.isclose(log_m2, (gap / 1.2775) * gap, rel_tol=1.e-13))


if __name__ == "__main__":
    unittest.main()
