"""NGQ transport, observation weights and conditional trace moment tests."""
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

DT = torch.float64


class TestNgqSampling(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv").get("V0231")
        src = (ROOT / "src/templates/locked_macro_dmft_skeleton.py").read_text()
        cls.m = types.ModuleType("macro_dmft")
        # Eight states let us enumerate every offset and every E1 proposal bin.
        exec(_bind_skeleton_constants(src.replace("\nS = 128\n", "\nS = 8\n"), spec), cls.m.__dict__)

    def initial_batch(self, count, seed):
        m = self.m
        step = m._ngq_functional_pushforward_step
        before = {}

        def inspect(**kwargs):
            before["states"] = kwargs["s_q"].clone()
            before["stream"] = kwargs["gen"].get_state()
            expected_trace = kwargs["env_gpu"]["interest"][kwargs["s_q"]]
            torch.testing.assert_close(kwargs["z_q"][:, -1], expected_trace)
            return step(**kwargs)

        with patch.object(m, "_ngq_functional_pushforward_step", side_effect=inspect):
            result = m.run_macro_dmft_condition(
                env_name="E1", feat_kind="G", N_dim=16, R_traj=10000,
                T_horizon=1, batch_B=1, gamma=.95, delta_m=.2,
                sigma_pi=.9, sigma_mu=1., eta_w=.1, eta_pi=.05,
                Q_particles=count, seed=seed, device_str="cpu",
            )
        self.assertEqual(result["Q_particles"], count)
        self.assertEqual(len(result["curve"]), 2)
        return before["states"], before["stream"]

    def test_full_cycles_preserve_states_and_path_rng(self):
        size = self.m.S
        seed = 137
        states, stream = self.initial_batch(3 * size, seed)
        self.assertTrue(torch.equal(states, torch.arange(size).repeat(3)))
        reference = torch.Generator().manual_seed(seed + 918273)
        self.assertTrue(torch.equal(stream, reference.get_state()))

    def test_partial_cycles_have_uniform_expected_mass(self):
        size = self.m.S
        # Use real seeds to cover all offsets once. The expectation over the
        # uniform offset is exact, including when Q is smaller than S.
        by_offset = {}
        for seed in range(256):
            gen = torch.Generator().manual_seed(seed + 918273)
            offset = torch.randint(size, (), generator=gen).item()
            by_offset[offset] = (seed, gen.get_state())
            if len(by_offset) == size:
                break
        self.assertEqual(len(by_offset), size)
        for count in (5, 2 * size + 3):
            mass = torch.zeros(size, dtype=torch.long)
            for offset, (seed, stream) in by_offset.items():
                states, actual_stream = self.initial_batch(count, seed)
                self.assertTrue(torch.equal(actual_stream, stream))
                self.assertTrue(torch.equal(states, (torch.arange(count) + offset) % size))
                mass += torch.bincount(states, minlength=size)
            self.assertTrue(torch.equal(mass, torch.full_like(mass, count)))

    def test_step11_observation_weights_do_not_change_the_next_batch(self):
        m = self.m
        moments = m._cramer_quenched_functional_moments

        def observe(skew):
            population = []

            def capture(z, *args):
                population.append(z.clone())
                mean, cov, weights = moments(z, *args)
                if skew:
                    weights = torch.arange(1, len(z) + 1, dtype=DT)
                    weights /= weights.sum()
                return mean, cov, weights

            with patch.object(m, "_cramer_quenched_functional_moments", side_effect=capture):
                result = m.run_macro_dmft_condition(
                    env_name="E1", feat_kind="G", N_dim=16, R_traj=10000,
                    T_horizon=6, batch_B=2, gamma=.95, delta_m=.2,
                    sigma_pi=.9, sigma_mu=1., eta_w=.1, eta_pi=.05,
                    Q_particles=19, seed=137, device_str="cpu",
                )
            self.assertEqual(len(population), 4)
            return torch.stack(population), result["curve"][-1]["w_norm"]

        raw, nominal_norm = observe(False)
        perturbed, skew_norm = observe(True)
        self.assertNotAlmostEqual(nominal_norm, skew_norm)
        self.assertTrue(torch.equal(raw, perturbed))

    def test_trace_moment_uses_carried_state_or_uniform_reset(self):
        catalog = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")
        src = (ROOT / "src/templates/locked_macro_dmft_skeleton.py").read_text()
        for cid, mode in (("V0238", "M"), ("V0263", "T")):
            with self.subTest(cid=cid):
                m = types.ModuleType("macro_dmft")
                exec(_bind_skeleton_constants(src.replace("\nS = 128\n", "\nS = 8\n"), catalog.get(cid)), m.__dict__)
                self.assertEqual(m.SAMPLING_MODE, mode)
                # Make every particle's largest policy gap occur at its own
                # carried state. A fixed test state cannot represent that law.
                states = torch.arange(m.S).roll(2)
                gap = torch.diag(torch.linspace(.5, 1.2, m.S, dtype=DT)).roll(2, dims=0)
                weights = torch.arange(1, m.S + 1, dtype=DT)
                weights /= weights.sum()
                moments = m._cramer_quenched_functional_moments

                def observe(z, *args):
                    mean, cov, _ = moments(z, *args)
                    return mean, cov, weights

                def synthetic_update(**kw):
                    z = kw["z_q"].clone()
                    z[:, m.S:2*m.S] = torch.linalg.solve(kw["K_psi"], gap.T).T
                    return states, z, 0., 0.

                with patch.object(m, "_ngq_functional_pushforward_step", side_effect=synthetic_update), \
                        patch.object(m, "_cramer_quenched_functional_moments", side_effect=observe):
                    result = m.run_macro_dmft_condition(
                        env_name="E1", feat_kind="G", N_dim=16, R_traj=10000,
                        T_horizon=1, batch_B=1, gamma=.95, delta_m=.2,
                        sigma_pi=.9, sigma_mu=1., eta_w=.1, eta_pi=.05,
                        Q_particles=m.S, seed=137, device_str="cpu",
                    )
                # Independent integral under the behavior action N(0,1).
                a = torch.linspace(-16., 16., 2049, dtype=DT)
                log_ratio = -.5*((a-gap[..., None])/.9)**2 + .5*a.square() - math.log(.9)
                density = torch.exp(-.5*a.square()) / math.sqrt(2.*math.pi)
                local = .95**2 * torch.trapezoid(density * torch.exp(2*log_ratio), a)
                carried = weights @ local[torch.arange(m.S), states]
                reset = weights @ local.mean(1)
                fixed_max = (weights @ local).max()
                self.assertLess(reset, fixed_max)
                self.assertLess(fixed_max, carried)
                expected = carried if mode == "M" else reset
                self.assertAlmostEqual(result["curve"][1]["tracked_log_m2"], math.log(expected), places=12)

    def test_markov_pushforward_is_a_conditional_expectation(self):
        m = self.m
        size, gamma = m.S, .95
        env = m.build_env_model("E1", gamma, 0., 1., 1., torch.device("cpu"))
        gram = torch.eye(size, dtype=DT)
        # Three frozen particles with distinct constant policies. The first
        # two share a state but induce different kernels. pi = mu makes rho=1.
        states = torch.tensor([1, 1, 4])
        gates = torch.tensor([.25, .5, .75], dtype=DT)
        means = math.sqrt(2.) * torch.special.ndtri(gates)
        trace = torch.tensor([1., 2., 100.], dtype=DT)
        z = torch.zeros((len(states), 3 * size + 1), dtype=DT)
        z[:, size:3 * size] = means[:, None]
        z[:, -1] = trace
        # E1 uses a refresh distribution q independent of the previous state
        # for each constant policy. It is also that policy's stationary law.
        q = (1. + .8 * (2. * gates[:, None] - 1.) * env["states"]) / size
        kernel = .75 * gram[states] + .25 * q
        next_trace = gamma * trace[:, None] + (1. - gamma) / (size * q)

        # Integrate the discrete state and trace exactly. Only the sign of
        # m + xi - Phi^{-1}(u1) matters, with xi - Phi^{-1}(u1) ~ N(0,2).
        # Its branch masses and the stay probability are quarters. Both
        # E1 refresh distributions have bin masses in multiples of 1/80.
        quarters = (torch.arange(4, dtype=DT) + .5) / 4
        u0, diff, u2 = torch.cartesian_prod(
            quarters, math.sqrt(2.) * torch.special.ndtri(quarters),
            (torch.arange(80, dtype=DT) + .5) / 80,
        ).T
        draws = len(diff)
        xi = diff.repeat_interleave(len(states))
        uniforms = [u0.repeat_interleave(len(states)), torch.full_like(xi, .5),
                    u2.repeat_interleave(len(states))]
        with patch.object(torch, "randn", return_value=xi), patch.object(torch, "rand", side_effect=uniforms):
            sp, zp, _, _ = m._ngq_functional_pushforward_step(
                env_idx=0, env_gpu=env, K_phi=gram, K_psi=gram,
                s_q=states.repeat(draws), z_q=z.repeat(draws, 1),
                alpha_mu=1., alpha_pi_e0=0., gamma=gamma, delta_m=0.,
                sigma_pi=1., sigma_mu=1., batch_B=1, eta_w=.1,
                eta_pi=.05, eta_y=.1, eta_f=.08, eta_mu_track=.1, gen=torch.Generator(),
            )
        # A single empirical draw differs from the integrated kernel.
        # The equal-weight expectation matches on both state and trace.
        indicators = gram[sp].reshape(draws, len(states), size)
        self.assertFalse(torch.allclose(indicators[0].mean(0), kernel.mean(0)))
        torch.testing.assert_close(indicators.mean(0), kernel)
        joint = indicators * zp[:, -1].reshape(draws, len(states), 1)
        torch.testing.assert_close(joint.mean((0, 1)), (kernel * next_trace).mean(0))


if __name__ == "__main__":
    unittest.main()
