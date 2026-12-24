"""Step 11 at the FP64 square and signed Gram contraction boundaries."""
import math
from pathlib import Path
import re
import sys
import types
import unittest
from unittest.mock import patch

import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from agents.agent_compute_codes import _bind_skeleton_constants
from core.config_catalog import ConfigCatalog
from validators.trace_observation import normalize_trace_observation

DT = torch.float64
SRC = (ROOT / "src/templates/locked_macro_dmft_skeleton.py").read_text()
BASE = re.sub(r"(?ms)^ *# BEGIN_NGQ_SCALED_NORMS\n.*?^ *# END_NGQ_SCALED_NORMS\n", "", SRC)
CATALOG = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")


def solver(cid="V0256", template=SRC):
    spec = CATALOG.get(cid)
    source = _bind_skeleton_constants(template, spec)
    m = types.ModuleType("ngq")
    exec(normalize_trace_observation(source, spec, "macro"), m.__dict__)
    return m


def first_batch(m):
    # Q=40, R=10 places the interpolated quantile between the third
    # and second largest values, as in the production Q=25600, R=10000.
    return m.run_macro_dmft_condition(
        env_name="E1", feat_kind="G", N_dim=10000, R_traj=10,
        T_horizon=10, batch_B=10, gamma=.9, delta_m=.2, sigma_pi=.85,
        sigma_mu=1., eta_w=.15, eta_pi=.08, Q_particles=40,
        seed=20761208, device_str="cpu",
    )


class TestNgqExtremeNorms(unittest.TestCase):
    def test_gaussian_sources_unchanged(self):
        for cid in ("V0212", "V0222", "V0242"):
            spec = CATALOG.get(cid)
            self.assertEqual(_bind_skeleton_constants(SRC, spec), _bind_skeleton_constants(BASE, spec))

    def test_ordinary_observations_are_bitwise_unchanged(self):
        for cid in ("V0238", "V0256"):
            old = first_batch(solver(cid, BASE))
            new = first_batch(solver(cid))
            self.assertEqual(old["curve"], new["curve"])
            for n in old["checkpoints"]:
                for k in ("cbar", "Vc", "ubar", "Vu"):
                    self.assertTrue(torch.equal(old["checkpoints"][n][k], new["checkpoints"][n][k]))

    def test_signed_cancellation_before_gram_reduction(self):
        m = solver()
        phi = m.build_highdim_feature_table("G", "phi", 10000, 0, torch.device("cpu"))
        k = phi @ phi.T
        z = torch.zeros((40, 3 * m.S + 1), dtype=DT)
        z[:, 0] = z[:, -1] = 1.
        z[::20, 0], z[::20, 1] = .92e154, -.29e154
        snapshot = z.clone()
        x = z[:, :m.S]
        self.assertFalse(torch.isfinite(((x @ k) * x).sum(1)[0]))
        # Dividing every charge by a common scale preserves the two hinges.
        v = torch.linalg.norm((x / 1.e154) @ phi, dim=1)
        t = torch.quantile(v, .95)
        raw = (1. + (v / t - 1.).clamp_min(0.).square()).reciprocal()
        mean, cov, w = m._cramer_quenched_functional_moments(z, 10, True, k)
        torch.testing.assert_close(w, raw / raw.sum(), rtol=2.e-12, atol=0.)
        self.assertTrue(torch.isfinite(mean).all() and torch.isfinite(cov).all())
        self.assertTrue(torch.equal(snapshot, z))

    def test_recover_finite_norm_rms_and_split_on_the_same_step(self):
        m = solver()
        push = m._ngq_functional_pushforward_step
        cases = (
            [(0, 0, 1.2e154), (1, 127, .95e154)],
            [(0, 0, .92e154), (0, 1, -.29e154), (20, 0, .92e154), (20, 1, -.29e154)],
            [(0, 0, 2.e154)],
            [(0, 0, 1.e170)],
        )
        for changes in cases:
            def inject(**kw):
                s, z, mu, pi = push(**kw)
                z[:, :m.S] = 0.
                z[:, 0] = z[:, -1] = 1.
                for i, j, value in changes:
                    z[i, j] = value
                return s, z, mu, pi

            with patch.object(m, "_ngq_functional_pushforward_step", side_effect=inject):
                result = first_batch(m)
            pt = result["curve"][-1]
            self.assertEqual(pt["t"], 10)
            self.assertIsNone(result["numerical_overflow_t"])
            self.assertTrue(all(math.isfinite(y) for y in pt.values() if isinstance(y, float)))
            self.assertEqual(result["split_unstable_t"], None if len(changes) == 4 else 10)
            if len(changes) == 1:
                # A finite hinge with a square outside FP64 still contributes
                # to the second moment even when its normalized weight rounds to zero.
                expected = math.sqrt(float(result["K_phi"][0, 0]) * 40 / 39)
                self.assertTrue(math.isclose(pt["w_rms"], expected, rel_tol=1.e-11))

    def test_covariance_when_the_weight_rounds_to_zero(self):
        m = solver()
        m.S = 1
        z = torch.ones((25600, 2), dtype=DT)
        z[0, 0] = 1.e170
        mean, cov, weights = m._cramer_quenched_functional_moments(z, 10000, True, torch.eye(1, dtype=DT))
        self.assertEqual(weights[0].item(), 0.)
        # The isolated row contributes 1/(Q-1) before the Bessel correction.
        self.assertTrue(math.isclose(float(cov[0, 0]), 1. / 25598, rel_tol=1.e-12))
        self.assertAlmostEqual(float(mean[0]), 1., places=12)

    def test_trace_rms_with_rounded_weight(self):
        m = solver("V0257")
        push = m._ngq_functional_pushforward_step

        def inject(**kw):
            s, z, mu, pi = push(**kw)
            z[:, :m.S] = 0.
            z[:, -1] = 1.
            z[0, -1] = 1.e200
            kw["trace_batch_rms"].fill_(1.)
            kw["trace_batch_rms"][0] = 0.5e200
            return s, z, mu, pi

        with patch.object(m, "_ngq_functional_pushforward_step", side_effect=inject):
            result = first_batch(m)
        self.assertIsNone(result["numerical_overflow_t"])
        pt = result["curve"][-1]
        self.assertAlmostEqual(pt["terminal_trace_rms"], math.sqrt(1 + 1 / 39))
        self.assertAlmostEqual(pt["trace_rms"], math.sqrt(1 + .25 / 39))

    def test_split_ignores_a_large_common_offset(self):
        m = solver("V0257")
        push = m._ngq_functional_pushforward_step

        def inject(**kw):
            s, z, mu, pi = push(**kw)
            z.zero_()
            z[:, 0] = 2. ** 600
            z[:, 1] = z.new_tensor([1., -1.] * 10 + [2., -2.] * 10)
            z[:, -1] = 1.
            return s, z, mu, pi

        with patch.object(m, "_ngq_functional_pushforward_step", side_effect=inject):
            result = first_batch(m)
        self.assertIsNone(result["numerical_overflow_t"])
        self.assertEqual(result["split_unstable_t"], 10)

    def test_offset_and_zero_weight(self):
        m = solver()
        # Feature row (1, 2), so ||b e0 + c Phi|| = hypot(b+c, 2c).
        c = torch.tensor([[.8e154], [-1.3e154], [0.]], dtype=DT)
        w = torch.tensor([0., .25, .75], dtype=DT)
        b = .5e154
        vals, mean = m._ngq_scaled_norms(c, torch.tensor([[math.sqrt(5.)]], dtype=DT), b, w)
        direct = [math.hypot(b+x, 2*x) for x in c[:, 0].tolist()]
        torch.testing.assert_close(vals, torch.tensor(direct, dtype=DT), rtol=1.e-13, atol=0.)
        self.assertTrue(math.isclose(mean, .25*direct[1] + .75*direct[2], rel_tol=1.e-13))
        expected = math.hypot(.5*direct[1], math.sqrt(.75)*direct[2])
        self.assertTrue(math.isclose(m._ngq_scaled_rms(vals, w), expected, rel_tol=1.e-13))

    def test_zero_threshold_still_discards_positive_outlier(self):
        m = solver()
        z = torch.zeros((40, m.S), dtype=DT)
        z[0, 0] = 2.e154
        mean, cov, w = m._cramer_quenched_functional_moments(z, 10, False, torch.eye(m.S, dtype=DT))
        self.assertEqual(w[0].item(), 0.)
        self.assertEqual(mean.abs().max().item(), 0.)
        self.assertEqual(cov.abs().max().item(), 0.)


if __name__ == "__main__":
    unittest.main()
