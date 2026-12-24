"""Independent checks for the TD/D batch, its covariance and the NGQ measure."""
import math
from pathlib import Path
import sys
import types
import unittest

import torch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from agents.agent_compute_codes import _bind_skeleton_constants, _build_micro_runtime_contract
from core.config_catalog import ConfigCatalog, compute_c2_and_tmax_theory
from schemas.step_contracts import build_micro_operator_specification
from validators.code_validator import ComputeCodeValidator, _check_td_d_transition
from validators.residual_alignment import stabilize_d_residual

CATALOG = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")
DT = torch.float64
CPU = torch.device("cpu")


def bind(number, role="macro", mutate=None):
    name = "micro_mc" if role == "micro" else "macro_dmft"
    spec = CATALOG.get(f"V{number:04d}")
    code = _bind_skeleton_constants((ROOT / f"src/templates/locked_{name}_skeleton.py").read_text(), spec)
    if mutate is not None:
        code = mutate(code)
    module = types.ModuleType(name)
    exec(code, module.__dict__)
    return module


class TestMacroContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.threads = torch.get_num_threads()
        torch.set_num_threads(2)

    @classmethod
    def tearDownClass(cls):
        torch.set_num_threads(cls.threads)

    def test_reset_observables_use_the_joint_law_once(self):
        # Identical start laws give no additional integration nodes on repetition.
        model = bind(264)
        s = model.S = 10
        d = 4 * s
        nodes = model.build_whitened_antithetic_nodes(2*d + 64, d, CPU)
        g = torch.Generator().manual_seed(901)
        table = torch.randn((s, s + 1), dtype=DT, generator=g)
        table[:, 0] = 1
        gram = table @ table.T
        factor = torch.randn((d, d), dtype=DT, generator=g) / d
        root = factor @ factor.T
        x = types.SimpleNamespace(
            cbar=torch.randn(d, dtype=DT, generator=g), Vc=root @ root,
            K_phi=gram, K_psi=gram, alpha_pi_e0=0.03, b_mu=0.3, alpha_mu=0.9,
            step_num=2, device=CPU, has_eta=True, has_exact=False, has_y=False,
            env={"_rollout_nodes": nodes})
        stats, w, pi, mu = model.evaluate_closed_gaussian_observables_runtime(x)
        self.assertEqual(len(w), len(nodes))
        samples = x.cbar + nodes @ root
        torch.testing.assert_close((samples - x.cbar).T @ (w[:, None] * (samples - x.cbar)), x.Vc)
        for i, (name, offset) in enumerate(zip(("w", "theta", "mu", "eta"), (0., .03, .27, 1.))):
            physical = samples[:, i*s:(i+1)*s] @ table
            physical[:, 0] += offset
            lengths = physical.norm(dim=1)
            self.assertAlmostEqual(stats[name + "_norm"], float(lengths.mean()), places=10)
            if name != "mu":
                self.assertAlmostEqual(stats[name + "_rms"], float(lengths.square().mean().sqrt()), places=10)
            if i in (1, 2):
                torch.testing.assert_close(pi if i == 1 else mu, physical @ table.T)
        x.Vc[2*s:3*s] = 0
        x.Vc[:, 2*s:3*s] = 0
        x.cbar[2*s:3*s] = 0
        _, _, _, mu = model.evaluate_closed_gaussian_observables_runtime(x)
        self.assertTrue(torch.all(mu == x.b_mu * x.alpha_mu))
        self.assertFalse(hasattr(bind(233), "_rollout_observables"))
        self.assertFalse(hasattr(bind(215), "_rollout_observables"))

    def test_all_66_td_d_batches_and_18_ngq_steps(self):
        ngq = 0
        for i in range(199, 265):
            with self.subTest(config=i):
                spec = CATALOG.get(f"V{i:04d}")
                self.assertEqual((spec.objective, spec.solver, spec.behavior), ("J", "TD", "D"))
                for prompt in (build_micro_operator_specification(spec), _build_micro_runtime_contract(spec)):
                    self.assertNotIn("4/3", str(prompt))
                    self.assertNotIn("eps_mix", str(prompt))
                _check_td_d_transition(bind(i, "micro"), "micro")
                if spec.has_emphatic_trace:
                    _check_td_d_transition(bind(i), "macro")
                    ngq += 1
        self.assertEqual(ngq, 18)

    def test_batch_replay_rejects_wrong_learned_successor_and_actor_timing(self):
        bad = bind(210, "micro", lambda s: s.replace("interest_cur, sp_b)", "interest_cur, s_b)"))
        with self.assertRaisesRegex(AssertionError, "learned"):
            _check_td_d_transition(bad, "micro")
        bad = bind(255, "macro", lambda s: s.replace("eta_mu_track * cpi\n", "eta_mu_track * cpi_next\n"))
        with self.assertRaisesRegex(AssertionError, "NGQ particle"):
            _check_td_d_transition(bad, "macro")

    def test_ngq_critic_kernel_trace_and_zero_quantile(self):
        d = bind(255)
        z = torch.zeros((100, 385), dtype=DT)
        k = torch.eye(128, dtype=DT)
        k[0, 0] = 4
        z[:, 1] = 1
        z[:, -1] = 1
        z[0, 0:2] = torch.tensor([1, 0])
        z[1, -1] = -3
        z[2, 176] = 1e6
        before = z.clone()
        mean, cov, weight = d._cramer_quenched_functional_moments(z, 10, True, k)
        expected = torch.ones(100, dtype=DT)
        expected[0], expected[1] = 1 / 2, 1 / 5
        expected /= expected.sum()
        torch.testing.assert_close(weight, expected)
        torch.testing.assert_close(mean, expected @ z)
        centered = z - mean
        torch.testing.assert_close(cov, centered.T @ torch.diag(expected) @ centered / (1 - expected @ expected))
        torch.testing.assert_close(z, before)
        z[:, :128] = 0
        z[0, 0] = 1
        _, _, w = d._cramer_quenched_functional_moments(z, 10, False, k)
        self.assertEqual(float(w[0]), 0.0)
        torch.testing.assert_close(w[1:], torch.full_like(w[1:], 1/99))

    def test_j1000_against_1000_dense_bellman_iterations(self):
        d = bind(210)
        pi = torch.stack([torch.linspace(-1, 1, 128, dtype=DT), torch.full((128,), 0.1, dtype=DT)])
        weights = torch.tensor([0.6, 0.4], dtype=DT)
        for name in ("E1", "E2", "E3+", "E3-"):
            env = d.build_env_model(name, 0.82, 0.35, 0.75, 1.05, CPU)
            gate = torch.special.ndtr((env["direction"] * pi + env["bias"]) / 1.25)
            P = env["P0"] + gate.unsqueeze(2) * env["P_diff"]
            r = (torch.exp(-0.5 * ((pi - env["states"]) / 1.25)**2) / 1.25
                 if name == "E1" else P @ env["rewards"])
            value = torch.zeros_like(r)
            for _ in range(1000):
                value = r + 0.995 * (P @ value.unsqueeze(2)).squeeze(2)
            actual = d.evaluate_policy_returns_macro_torch(env, pi, 0.75, weights=weights)
            self.assertAlmostEqual(actual, float(weights @ value.mean(1)), places=9)

    def test_kesten_exponent_requires_trace_and_a_root(self):
        for i in (240, 233):
            spec = CATALOG.get(f"V{i:04d}")
            m = bind(i)
            for gamma, gap, sp, sm in (
                (.95, .15, 1.25, 1.), (.95, .15, 1.6, 1.), (.96, .05, .95, 1.),
                (.95, .15, 1., 1.), (.95, 0., 1., 1.), (.5, 0., .8, 1.),
            ):
                with self.subTest(config=i, gamma=gamma, sp=sp, gap=gap):
                    catalog = compute_c2_and_tmax_theory(spec, gamma, gap, sp, sm)
                    live = m.compute_theoretical_c2_and_tmax(gamma, gap, sp, sm, 10000)
                    pole = sp**2 / (sp**2 - sm**2) if sp > sm else None
                    self.assertEqual(live["pareto_p_pole"], pole)
                    self.assertEqual(catalog["pareto_p_pole"], pole)
                    k = live["kesten_kappa"]
                    if not spec.has_emphatic_trace or gap == 0.0:
                        self.assertIsNone(k)
                        self.assertIsNone(catalog["kesten_kappa"])
                        continue
                    self.assertEqual(catalog["kesten_kappa"], round(k, 6))
                    self.assertGreater(k, 1.)
                    if pole is not None:
                        self.assertLess(k, pole)
                    if sp == .95:
                        self.assertGreater(k, 40.)
                    self.assertAlmostEqual(m._mellin_lambda(k, gamma, gap, sp, sm), 0., places=12)

    def test_rollout_compresses_only_exact_duplicate_policy_pairs(self):
        for i in (240, 247):
            m = bind(i, mutate=lambda s: s.replace("\nS = 128\n", "\nS = 8\n").replace(
                "in (1, 2, 4, 8, 16, 32, 64):", "in (1, 2, 4):"))
            env = m.build_env_model("E2", .9, .2, .85, 1., CPU)
            K = torch.eye(8, dtype=DT)
            solver = m.ClosedGaussianMacroDMFT(env, K, K, .9, .2, .85, 1., .15, .08, 3)
            for n in (1, 2):
                self.assertTrue(solver.step())
                stats, w, pi, mu = m._tracked_policy_quadrature(solver, {})
                m.SAMPLING_MODE = "M"
                ref, all_w, all_pi, all_mu = m._tracked_policy_quadrature(solver, {})
                m.SAMPLING_MODE = "T"
                self.assertEqual(len(all_w), 8 * len(w))
                torch.testing.assert_close(w, all_w.reshape(8, -1).sum(0))
                for short, full, sig in ((pi, all_pi, .85), (mu, all_mu, 1.)):
                    self.assertTrue(torch.equal(short.repeat(8, 1), full))
                    self.assertAlmostEqual(
                        m.evaluate_policy_returns_macro_torch(env, short, sig, weights=w),
                        m.evaluate_policy_returns_macro_torch(env, full, sig, weights=all_w), places=10)
                if solver.has_exact:
                    self.assertAlmostEqual(stats["exact_norm"], ref["exact_norm"], places=12)
            solver.mu1_mat[0, 16] += 1.e-9
            self.assertEqual(len(m._tracked_policy_quadrature(solver, {})[1]), len(all_w))

    def test_v0210_exact_learned_joint_moments_by_direct_action_integral(self):
        d = bind(210)
        gamma, sp, sm = 0.995, 0.75, 1.05
        env = d.build_env_model("E1", gamma, 0.5, sp, sm, CPU)
        x = env["states"]
        v, pi, mu, f = 0.5 * x, 0.25 * x, 0.5 - 0.2 * x, 1.0 + 0.3 * x
        edge = d.eval_conditional_edge_kernels_runtime(
            env, gamma, sp, sm, 0.18, 0.10, 0.15, 0.08, 1,
            v[None, :], pi[None, :], mu[None, :], None, f[None, :])
        eye, p0 = torch.eye(128, dtype=DT), torch.full((128,), 1/128, dtype=DT)
        def transition(m, sig):
            return env["P0"] + torch.special.ndtr(m / math.sqrt(1 + sig**2))[:, None] * env["P_diff"]
        q = torch.linalg.solve(eye - transition(mu, sm).T + 1/128, p0)
        exact = torch.linalg.solve(eye - gamma * transition(pi, sp).T, (1 - gamma) * p0) / q
        torch.testing.assert_close(edge["f_exact"][0], exact, rtol=1e-11, atol=1e-13)
        xi = torch.linspace(-12, 12, 24001, dtype=DT)
        for s, j in [(15, 15), (35, 80), (110, 21)]:
            a = mu[s] + sm * xi
            rho = (sm/sp) * torch.exp(0.5 * (xi**2 - ((a - pi[s])/sp)**2))
            delta = torch.exp(-0.5 * (a - x[s])**2) + gamma * v[j] - v[s]
            trans = env["P0"][s, j] + torch.special.ndtr(a) * env["P_diff"][s, j]
            density = torch.exp(-xi**2 / 2) * trans / math.sqrt(2 * math.pi)
            w = 0.18 * exact[s] * rho * delta
            actor = 0.10 * f[s] * rho * delta * (a - pi[s]) / sp**2
            eta = 0.08 * ((1 - gamma) / (128 * q[j]) + gamma * rho * f[s] - f[j])
            for key, mark in {"ww":w*w, "wa":w*actor, "aa":actor**2,
                              "we":w*eta, "ae":actor*eta, "ee":eta**2}.items():
                actual = edge["q_" + key][0, s, j]
                expected = torch.trapezoid(density * mark, xi)
                torch.testing.assert_close(actual, expected, rtol=2e-7, atol=2e-12, msg=lambda m: key + " " + m)

    def test_near_pole_gaussian_marks_against_density_integrals(self):
        d = bind(213)
        sp, sm = 1.38, 1.0
        a = torch.linspace(-64, 64, 32001, dtype=DT)
        for name in ("E1", "E2", "E3+", "E3-"):
            env = d.build_env_model(name, 0.95, 0.15, sp, sm, CPU)
            x = env["states"]
            v, pi, mu, f = 0.25 * x, 0.07 * x, 0.15 + 0.02 * x, 1.0 - 0.1 * x
            edge = d.eval_conditional_edge_kernels_runtime(
                env, 0.95, sp, sm, 0.12, 0.06, 0.1, 0.08, 10,
                v[None, :], pi[None, :], mu[None, :], None, f[None, :])
            for i, j in ((0, 0), (64, 65), (127, 126)):
                trans = env["P0"][i, j] + env["P_diff"][i, j] * torch.special.ndtr(
                    env["direction"][i] * a + env["bias"][i])
                reward = torch.exp(-0.5 * (a - x[i])**2) if name == "E1" else env["rewards"][j]
                delta = reward + 0.95 * v[j] - v[i]
                log_pi = -0.5 * ((a - pi[i])/sp)**2 - math.log(sp)
                log_mu = -0.5 * ((a - mu[i])/sm)**2 - math.log(sm)
                wt = torch.exp(2 * log_pi - log_mu) * trans / math.sqrt(2 * math.pi)
                w = 0.012 * f[i] * delta
                actor = 0.006 * edge["f_exact"][0, i] * delta * (a - pi[i]) / sp**2
                for key, mark in {"q_ww":w*w, "q_wa":w*actor, "q_aa":actor**2, "Z2_0":1.0}.items():
                    torch.testing.assert_close(
                        edge[key][0, i, j], torch.trapezoid(wt * mark, a), rtol=3e-12, atol=2e-17,
                        msg=lambda m: f"{name} ({i},{j}) {key} {m}")
                for power in ((0, 1) if name == "E1" else (0,)):
                    marks = d._normal_edge_marks(env, pi[None], sp**2, pi[None], sp**2, reward_power=power)
                    wt1 = torch.exp(log_pi) * trans * reward**power / math.sqrt(2 * math.pi)
                    score = (a - pi[i]) / sp**2
                    for actual, mark in zip(marks, (1.0, score, score**2 - sp**-2)):
                        torch.testing.assert_close(actual[0, i, j], torch.trapezoid(wt1*mark, a),
                                                   rtol=3e-12, atol=3e-16)

    def test_d_pole_uses_gap_variance_and_positive_mass(self):
        d = bind(229)
        solver = types.SimpleNamespace(K_psi=torch.eye(128, dtype=DT), B=1, env={}, is_markov=True, step_num=1,
            use_two_phase=False, refresh_dynamic_behavior_kernel=lambda: None)
        # Both policies share the same random field. Their individual variances
        # exceed the threshold, but their difference is deterministic.
        u = torch.zeros((384,), dtype=DT)
        u[128] = u[256] = 5
        solver.Vc = torch.outer(u, u)
        solver.W1_ten = solver.Vc[None, :, :].expand(128, -1, -1)
        solver.p1_vec = torch.full((128,), 1/128, dtype=DT)
        d._LockedGaussianRuntimeBase._update_vs_diagnostics(solver)
        self.assertEqual((solver.max_vs, solver.max_gap_var, solver.max_cond_vs), (25, 0, 0))
        solver.W1_ten = solver.W1_ten.clone()
        solver.W1_ten[0, 128, 128] += 2
        solver.p1_vec[0] = 1e-6
        d._LockedGaussianRuntimeBase._update_vs_diagnostics(solver)
        self.assertEqual(solver.max_cond_vs, 2)

    def test_singular_covariance_does_not_randomize_deterministic_charges(self):
        m = bind(203)
        W = torch.tensor([[2., 0., 2.], [0., 0., 0.], [2., 0., 2.]], dtype=DT)
        batch = torch.stack((W, W * 1e-35, torch.zeros_like(W), torch.eye(3, dtype=DT)))
        for arg in (W, batch, batch[:1].expand(4, -1, -1)):
            F = m.batch_psd_factor_torch(arg)
            torch.testing.assert_close(F @ F.mT, arg, rtol=1e-13, atol=0.)
            self.assertEqual(float(F[..., 1, :].reshape(-1, 3)[0].abs().max()), 0.)
        for i in (203, 212):
            m = bind(i)
            env = m.build_env_model("E1", .9, .2, .85, 1., CPU)
            eye = torch.eye(128, dtype=DT)
            s = m.ClosedGaussianMacroDMFT(env, eye, eye, .9, .2, .85, 1., .15, .08, 10)
            self.assertTrue(s.step())
            self.assertGreater(s.W1_mat.abs().max().item(), 0.)
            F = m.batch_psd_factor_torch(s.W1_mat)
            samples = s.Z_nodes @ F.T
            self.assertEqual(float(samples[:, 256:384].abs().max()), 0.)
            torch.testing.assert_close(samples.T @ samples / len(samples), s.W1_mat, atol=1e-16, rtol=1e-11)

    def test_ngq_reference_pole_is_diagnostic_even_when_split_is_unstable(self):
        d = bind(255)
        def forced_step(**args):
            z = args["z_q"].clone()
            z[0, 128] += 100
            return args["s_q"], z, args["alpha_mu"], args["alpha_pi_e0"]
        d._ngq_functional_pushforward_step = forced_step
        result = d.run_macro_dmft_condition(
            env_name="E1", feat_kind="G", N_dim=32, R_traj=512, Q_particles=512,
            T_horizon=3, batch_B=1, gamma=0.91, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.0,
            eta_w=0.15, eta_pi=0.08, device_str="cpu")
        self.assertEqual(result["return_protocol"], "J1000_uniform_gamma_0.995")
        self.assertTrue(result["curve"][1]["return_evaluated"])
        self.assertEqual(result["Q_particles"], 512)
        self.assertIsNone(result["macro_pole_cross_t"])
        self.assertIsNone(result["numerical_overflow_t"])
        self.assertEqual(result["gaussian_reference_pole_t"], 1)
        self.assertEqual(result["split_unstable_t"], 1)
        self.assertEqual(len(result["curve"]), 4)

    def test_markov_endpoint_joint_moments_against_direct_gaussian_integral(self):
        # Rank-one old law. Six equally weighted nodes reproduce a three-point
        # normal rule. Independently integrate deterministic endpoint moments
        # with a 12-point Hermite rule, including nonlinear q_mu, d_pi and i.
        d = bind(229, mutate=lambda s: s.replace("\nS = 128\n", "\nS = 8\n").replace(
            "in (1, 2, 4, 8, 16, 32, 64):", "in (1, 2, 4):"))
        n, gamma, sp, sm = d.S, 0.91, 0.75, 1.05
        K = d.build_asymptotic_limiting_gram("G", "phi", CPU)
        gen = torch.Generator().manual_seed(7662)
        mean = 0.025 * torch.randn(n, 4 * n, dtype=DT, generator=gen)
        directions = 0.007 * torch.randn(n, 4 * n, dtype=DT, generator=gen)
        directions[:, 0] = 0.01
        cov = directions[:, :, None] * directions[:, None, :]
        nodes = torch.zeros(n, 6, 4 * n, dtype=DT)
        nodes[:, 0] = math.sqrt(3) * directions / directions.norm(dim=1, keepdim=True)
        nodes[:, 1] = -nodes[:, 0]
        z, wt = d._gauss_hermite_normal_nodes(12, CPU)
        prob = torch.linspace(1, 8, n, dtype=DT)
        prob /= prob.sum()
        for name, B, low in (("E1", 4, False), ("E2", 4, False), ("E2", 4, True), ("E2", 1, False)):
            env = d.build_env_model(name, gamma, 0.5, sp, sm, CPU)
            env["_eta_mu_track"] = 0.10
            args = dict(env_gpu=env, K_phi=K, K_psi=K, p_in=prob,
                        P_pows=None, MZ_pows=None, Z_state=nodes, zero_reward_only=low,
                        alpha_mu=0.85, alpha_pi_e0=0.04, gamma=gamma, delta_m=0.5, sigma_pi=sp,
                        sigma_mu=sm, eta_w=0.15, eta_pi=0.08, eta_y=0.15, eta_f=0.08, batch_B=B)
            expected = [torch.zeros_like(a) for a in (prob, mean, cov)]
            for zi, wi in zip(z, wt):
                ref = d.propagate_markov_bridge_runtime(
                    **args, mu_in=mean + zi * directions, W_in=torch.zeros_like(cov))
                for total, val in zip(expected, ref):
                    total += wi * val
            if B == 1:
                # The single-edge propagator uses common nodes across states.
                # Project the same normal rule onto all eight rank-one supports.
                unit = directions / directions.norm(dim=1, keepdim=True)
                axis = torch.linalg.pinv(unit) @ torch.ones(n, dtype=DT)
                shared = torch.zeros_like(nodes[0])
                shared[0] = math.sqrt(3) * axis
                shared[1] = -shared[0]
                env["_single_edge_nodes"] = shared
            actual = d.propagate_markov_bridge_runtime(**args, mu_in=mean, W_in=cov)
            for true, approx in zip(expected, actual):
                torch.testing.assert_close(approx, true, atol=4e-10, rtol=1e-7)

    def test_markov_low_mass_components_and_psd_refinement(self):
        d = bind(229, mutate=lambda s: s.replace("\nS = 128\n", "\nS = 8\n"))
        p = torch.tensor([1e-15, 1.0 - 1e-15], dtype=DT)
        mu, cov = d._LockedGaussianRuntimeBase._moments_to_cond(p, p[:, None], 3 * p[:, None, None])
        torch.testing.assert_close(mu, torch.ones_like(mu))
        torch.testing.assert_close(cov, 2 * torch.ones_like(cov))
        # A non-roundoff negative component triggers fresh integration at
        # the very same old step. Record any remaining correction separately.
        env = d.build_env_model("E1", 0.95, 0.3, 0.8, 1.0, CPU)
        K = torch.eye(8, dtype=DT)
        solver = d.ClosedGaussianMacroDMFT(env, K, K, 0.95, 0.3, 0.8, 1., 0.15, 0.08, 4)
        solver.markov_psd_audit = {
            key: {"batches": 0, "component_count": 0, "raw_min_eigenvalue": 0.0,
                  "worst_component": None, "worst_total": None}
            for key in ("before_refinement", "applied")
        }
        attempts = []
        def advance():
            attempts.append((solver.step_num, solver.env.get("_bridge_blocks", 1)))
            solver.step_num += 1
            solver.W1_ten = torch.eye(32, dtype=DT).repeat(8, 1, 1)
            solver.W1_ten[5, 1, 1] = -0.125
            return True
        solver.step = advance
        self.assertTrue(d._advance_tracked_markov(solver))
        self.assertEqual(attempts, [(0, 1), (0, 4)])
        self.assertEqual(solver.W1_ten[5, 1, 1], 0)
        report = solver.markov_psd_audit["applied"]
        self.assertEqual(report["component_count"], 1)
        self.assertEqual(report["worst_component"]["state_index"], 5)
        self.assertEqual(report["raw_min_eigenvalue"], -0.125)
        self.assertEqual(report["worst_total"]["t"], 4)
        self.assertGreater(report["worst_total"]["relative_pct"], 0)

    def test_shifted_common_policy_retains_innovation(self):
        for role, ci in (("micro", 210), ("macro", 255)):
            bad = bind(ci, role, lambda s: s.replace("(m_mu_s - m_pi_s) + sigma_mu * xi", "a - m_pi_s"))
            with self.assertRaises(AssertionError):
                _check_td_d_transition(bad, role)

    def test_v0233_stable_actor_score_scale_and_shift(self):
        validator = ComputeCodeValidator(sys.executable)
        spec = CATALOG.get("V0233")
        template = (ROOT / "src/templates/locked_macro_dmft_skeleton.py").read_text()
        full = _bind_skeleton_constants(template, spec)
        slot = full.split("# === BEGIN_AGENT_NGQ_QUENCHED_MACRO_SLOT ===")[1].split(
            "# === END_AGENT_NGQ_QUENCHED_MACRO_SLOT ===")[0].strip()
        for expr in ("u_pi_act/(sigma_pi*sigma_pi)", "u_pi_act / sigma_pi / sigma_pi",
                     "u_pi_act * sigma_pi**(-2)", "u_pi_act / pow(sigma_pi, 2.0)",
                     "u_pi_act / sigma_pi", "u_pi_act"):
            # Keep the correct exponent in log_rho even in the broken actor cases.
            candidate = slot.replace("u_pi_act / sig_pi2", expr)
            stable = stabilize_d_residual(candidate, spec)
            code = full.replace(slot, stable)
            valid, reason = validator.validate_parameter_mathematics(code, stable, "macro", spec)
            self.assertEqual(valid, expr not in ("u_pi_act / sigma_pi", "u_pi_act"), (expr, reason))
            if valid:
                module = types.ModuleType("v0233")
                exec(code, module.__dict__)
                metrics = _check_td_d_transition(module, "macro")
                self.assertEqual(metrics["naive_zero_residuals"], metrics["draws"])
                self.assertLess(metrics["actor_max_abs_error"], 1e-12)
                self.assertGreater(metrics["actor_max_abs_reference"], 0.01)

    def test_d_zero_reward_survival_uses_conditional_behavior(self):
        d = bind(199)
        gamma, sp, sm = 0.91, 0.75, 1.05
        env = d.build_env_model("E3+", gamma, 0.5, sp, sm, CPU)
        eye = torch.eye(128, dtype=DT)
        solver = d.ClosedGaussianMacroDMFT(env_gpu=env, K_phi=eye, K_psi=eye, gamma=gamma,
            delta_m=0.5, sigma_pi=sp, sigma_mu=sm, eta_w=0.15, eta_pi=0.08, batch_B=4, Q_particles=64)
        solver.alpha_mu = 0.35
        solver.cbar[256:384] = 1.4
        solver.refresh_dynamic_behavior_kernel()
        q0 = d.build_env_model("E3+", gamma, 0.5 * 0.35, sp, sm, CPU)["q"]
        survival = float(q0 @ env["zero_mask"])**4
        self.assertAlmostEqual(solver.alpha0, survival, places=11)
        self.assertGreater(abs(solver.alpha0 - float(solver.env["q"] @ env["zero_mask"])**4), 1e-3)

    def test_ngq_numeric_failure_excludes_first_bad_point(self):
        d = bind(255)
        def overflow(**args):
            z = args["z_q"].clone()
            z[0, 128] = 1e180
            return args["s_q"], z, args["alpha_mu"], args["alpha_pi_e0"]
        d._ngq_functional_pushforward_step = overflow
        result = d.run_macro_dmft_condition(
            env_name="E1", feat_kind="G", N_dim=32, R_traj=512, Q_particles=64,
            T_horizon=3, batch_B=1, gamma=0.91, delta_m=0.20, sigma_pi=0.85, sigma_mu=1.0,
            eta_w=0.15, eta_pi=0.08, device_str="cpu")
        self.assertIsNone(result["macro_pole_cross_t"])
        self.assertIsNone(result["split_unstable_t"])
        self.assertEqual(result["numerical_overflow_t"], 1)
        self.assertEqual(len(result["curve"]), 1)
        self.assertEqual(set(result["checkpoints"]), {0})

    def test_gaussian_metadata_and_innate_pole_are_separate(self):
        d = bind(210)
        result = d.run_macro_dmft_condition(
            env_name="E1", feat_kind="G", N_dim=32, R_traj=64, Q_particles=10000,
            T_horizon=3, batch_B=1, gamma=0.91, delta_m=0.20, sigma_pi=1.5, sigma_mu=1.0,
            eta_w=0.15, eta_pi=0.08, device_str="cpu")
        self.assertEqual(result["macro_pole_cross_t"], 0)
        self.assertIsNone(result["numerical_overflow_t"])
        self.assertIsNone(result["Q_particles"])
        self.assertEqual(result["Q_particles_requested"], 10000)
        self.assertEqual(result["gaussian_state_nodes"], 1536)
        self.assertEqual(len(result["curve"]), 1)

    def test_iid_tracking_closure_depends_only_on_current_moments(self):
        d = bind(210, mutate=lambda s: s.replace("\nS = 128\n", "\nS = 8\n"))
        env = d.build_env_model("E1", 0.9, 0.3, 0.75, 1.05, CPU)
        n, dim = d.S, d.S*4
        eye = torch.eye(n, dtype=DT)
        mu = torch.zeros(dim, dtype=DT)
        kwargs = dict(env_gpu=env, K_phi=eye, K_psi=eye,
            Z_nodes=d.build_whitened_antithetic_nodes(2*dim + 16, dim, CPU),
            mu=mu, W=torch.eye(dim, dtype=DT)*0.005, alpha_mu=0.7, alpha_pi_e0=0.1,
            gamma=0.9, delta_m=0.3, sigma_pi=0.75, sigma_mu=1.05,
            eta_w=0.15, eta_pi=0.08, eta_y=0.15, eta_f=0.08, batch_B=3)
        baseline = d.propagate_iid_gaussian_runtime(**kwargs)
        env["_iid_dyn_mu"] = mu
        env["_iid_dyn_fibers"] = torch.ones_like(kwargs["Z_nodes"])
        alternate = d.propagate_iid_gaussian_runtime(**kwargs)
        for a, b in zip(baseline, alternate):
            torch.testing.assert_close(a, b, rtol=0, atol=0)
