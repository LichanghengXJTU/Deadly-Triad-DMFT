"""The Gaussian used after merging rare Markov phases can cross a second-moment pole."""
from pathlib import Path
import sys
import unittest

import torch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_macro_contracts import bind, CATALOG, CPU, DT


def example(number=217, *, batch=10, field=0, gap_shift=0., common=0., mass=1.e-5):
    model = bind(number)
    s = model.S = 4
    d = s * len(CATALOG.get(f"V{number:04d}").active_sectors)
    x = object.__new__(model.ClosedGaussianMacroDMFT)
    x.device, x.D, x.B = CPU, d, batch
    x.env = {"env_name": "E2", "has_low_reward_phase": True}
    x.use_two_phase = x.is_markov = x.has_beta = True
    x.step_num, x.diverged = 1, False
    x.refresh_dynamic_behavior_kernel = lambda: None
    x.K_psi = torch.eye(s, dtype=DT, device=CPU)
    x.v_crit = (2 * 1.0**2 - .80**2) / 2  # S2, E2, A4
    # Starts 0 and 1 are low-reward states. The global phase-0 mass is 5e-5,
    # whereas the conditional mixing weight at start 0 is 1/10.
    x.p0_vec = torch.tensor([mass, 5.e-5 - mass, 0., 0.], dtype=DT, device=CPU)
    x.p1_vec = torch.tensor([9 * mass, 0., 1 - 5.e-5 - 9 * mass, 0.], dtype=DT, device=CPU)
    x.mu0_mat = torch.zeros((s, d), dtype=DT, device=CPU)
    x.mu1_mat = torch.zeros_like(x.mu0_mat)
    x.W0_ten = torch.zeros((s, d, d), dtype=DT, device=CPU)
    x.W1_ten = torch.zeros_like(x.W0_ten)
    gap = torch.zeros(d, dtype=DT, device=CPU)
    shared = torch.zeros_like(gap)
    gap[s+field], gap[2*s+field] = .5, -.5
    shared[s+field] = shared[2*s+field] = 1.
    x.mu0_mat[0] = (gap_shift + 2) * gap + common * shared
    x.mu1_mat[0] = gap_shift * gap - common * shared
    x.W0_ten[0] = .01 * gap.outer(gap) + common**2 * shared.outer(shared)
    x.W1_ten[0] = .50 * gap.outer(gap) + common**2 * shared.outer(shared)
    return x


def diagnose(x):
    x.cbar, x.Vc = x.total_moments()
    x._update_vs_diagnostics()
    return x.max_cond_vs


class MarkovMergePoleTests(unittest.TestCase):
    def test_e2_a4_before_next_batch_for_all_markov_gaussian_pairs(self):
        configs = []
        for i in range(199, 265):
            spec = CATALOG.get(f"V{i:04d}")
            if spec.sampling == "M" and spec.dmft_route == "GAUSSIAN_10_STEP":
                configs.append(i)
        self.assertEqual(len(configs), 16)
        self.assertIn(217, configs)
        for number in configs:
            with self.subTest(number=number):
                x = example(number)
                self.assertAlmostEqual(x.v_crit, .68)
                fields = ("p0_vec", "p1_vec", "mu0_mat", "mu1_mat", "W0_ten", "W1_ten")
                before = {name: getattr(x, name).clone() for name in fields}
                # E[Y^2 | start=0] - E[Y | start=0]^2 = .1*(.01+4) + .9*.50 - .2^2.
                self.assertAlmostEqual(diagnose(x), .811, places=13)
                self.assertLess(x.max_gap_var, x.v_crit)
                self.assertFalse(x.step())
                self.assertTrue(x.diverged)
                for field, original in before.items():
                    torch.testing.assert_close(getattr(x, field), original, rtol=0, atol=0)

    def test_only_reachable_policy_fields_count(self):
        # Phase means differ along field 1 at start 0. The Gram row at start 0
        # sees only a quarter of that difference. E2 can reach field 1 after one edge.
        for batch, expected in ((1, .811 / 16), (2, .811), (10, .811)):
            with self.subTest(batch=batch):
                x = example(batch=batch, field=1)
                x.K_psi[0, 1] = x.K_psi[1, 0] = .25
                self.assertAlmostEqual(diagnose(x), expected, places=13)
        self.assertAlmostEqual(diagnose(example(batch=1)), .811)

    def test_gap_translation_and_correlated_policy_noise_cancel(self):
        x = example(gap_shift=-7., common=3.)
        self.assertAlmostEqual(diagnose(x), .811, places=12)

    def test_zero_mass_and_arbitrarily_small_positive_mass(self):
        for mass in (1.e-5, 1.e-40):
            x = example(mass=mass)
            # Each absent component, including both components of start 3, is irrelevant.
            for p, mu, w in ((x.p0_vec, x.mu0_mat, x.W0_ten), (x.p1_vec, x.mu1_mat, x.W1_ten)):
                mu[p == 0, 4] = 100.
                w[p == 0, 4, 4] = 100.
            self.assertAlmostEqual(diagnose(x), .811, places=13)
        self.assertEqual(diagnose(example(mass=0.)), 0.)

    def test_no_merge_at_or_above_phase_threshold(self):
        for total in (1.e-4, .3):
            x = example()
            x.p0_vec[1] = total - x.p0_vec[0]
            x.p1_vec[2] = 1. - total - x.p1_vec[0]
            self.assertAlmostEqual(diagnose(x), .50)
        x = example()
        x.p0_vec.zero_()
        x.p1_vec[2] = 1. - x.p1_vec[0]
        self.assertAlmostEqual(diagnose(x), .50)

    def test_merge_does_not_replace_original_component_peak(self):
        x = example()
        x.mu0_mat.zero_()
        x.W0_ten[0].zero_()
        x.W0_ten[0, 4, 4] = .9
        self.assertAlmostEqual(diagnose(x), .9)


if __name__ == "__main__":
    unittest.main()
