"""Regression pairs distilled from misaligned D artifacts. No API or GPU needed."""
from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from core.config_catalog import ConfigCatalog
from schemas.step_contracts import build_dmft_step_contracts
from validators.wolfram_validator import WolframStepValidator
from validators.operator_alignment import (
    _audit_implementation, audit_alignment, audit_micro_symbols, audit_proposition, audit_text,
)


class TestOperatorAlignment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = ConfigCatalog(ROOT / "data" / "linear_v_1584_configurations.tsv")

    def check_pair(self, cid, stage, rule, wrong, right, language="tex"):
        spec = self.catalog.get(cid)
        self.assertIn(rule + ":", " ".join(audit_text(spec, stage, wrong, language)))
        self.assertEqual([], audit_text(spec, stage, right, language))

    def test_orphan_wolfram_terms_do_not_pass_a_reduced_check(self):
        from validators.wolfram_validator import WolframSymbolicKernel
        with self.assertRaisesRegex(ValueError, "Detached"):
            WolframSymbolicKernel().execute_script(
                'a=x-y\n+u-v;\nb=-(y-x)\n+2(u-v);\nAssertZero["phase",Expand[a-b]];')
        self.assertTrue(WolframSymbolicKernel().execute_script(
            'a=(x-y\n+u-v);\nb=-(y-x)+(u-v);\nAssertZero["phase",Expand[a-b]];')[0])

    def test_ngq_physical_and_scaled_covariances(self):
        formula = r"P_{n+1}^{\mathrm{macro}}=N[M_{n+1}^{(R)}]_{cc}"
        variable = r"\xi=\sqrt{N}(c-\bar c),\quad "
        physical = r",\quad V_c=P_{n+1}^{\mathrm{macro}}/N"
        for bad in (formula, variable + formula, formula + physical):
            self.check_pair("V0232", "Step11", "NGQ_WIDTH", bad, variable + formula + physical)

    def test_summary_and_singular_phase(self):
        self.check_pair("V0208", "Step10", "MULTIPLIER", "Keep the exact critic and unit actor",
                        "Keep the exact critic and fixed actor", "summary")
        self.assertFalse(audit_text(self.catalog.get("V0199"), "Step07",
                                    "The I path uses unit critic and unit actor emphasis.", "summary"))
        square = r"\mu_n^\top C_n^{-1}\mu_n"
        self.check_pair("V0213", "Step08", "SINGULAR_PHASE",
                        r"\det C_n=0\Longrightarrow C_n^{+}.\\" + square,
                        r"\det C_n=0:\quad q=\mu_n+C_n^{1/2}\xi.\\\det C_n>0:\quad " + square)

    def test_single_offset_in_full_gaussian_means(self):
        gap = r"m_{\mu,n}(s)-m_{\pi,n}(s)"
        lhs = r"\tau_{n}(s)="
        expanded = r"\beta_n+\frac{(\theta_n^\mu-\theta_n^\pi)^\top\psi(s)}{\sqrt M}"
        for rhs in (r"\beta_{n}+" + gap, gap + r"+(b_{\mu,n}-b_{\pi,n})"):
            self.check_pair("V0204", "Step09", "DOUBLE_OFFSET", lhs + rhs,
                            lhs + gap + "=" + expanded)

    def test_behavior_scope_and_nonpolicy_epsilon(self):
        mixture = r"\rho_{n,b}=\frac{L_{n,b}}{(1-\varepsilon)L_{n,b}+\varepsilon}"
        for stage in ("Micro", "Step01", "Step05", "Step09", "Step10"):
            self.check_pair("V0205", stage, "MIXTURE", mixture,
                            r"\rho_{n,b}=L_{n,b},\quad\varepsilon_{f,n,b}=0")
            self.assertFalse(audit_text(self.catalog.get("V0067"), stage, mixture))
        self.check_pair("V0251", "Step05", "MIXTURE", r"\rho_{n,b}\in(0,\tfrac{4}{3}]",
                        r"\rho \le \frac{5}{4}\exp(25B_\tau^2/18)")

    def test_formal_statement_and_master_need_the_right_ratio(self):
        for stage in ("Step09", "MasterChain"):
            self.check_pair("V0255", stage, "MIXTURE",
                            "(Step09_rhoCompact L_B < 4 / 3).",
                            "(* rho < 4/3 is invalid *) (rho <= L_B).", "coq")
            self.check_pair("V0255", stage, "MIXTURE",
                            "theorem cap : ρ ≤ 4 / 3 := by",
                            "-- ρ ≤ 4 / 3 is invalid\ntheorem localCap : ρ ≤ L_B := by", "lean")
        self.check_pair("V0255", "Step09", "MIXTURE", "rho = 4*L/(3*L+1);", "rho = L;", "wls")

    def test_independent_track_and_joint_force_are_both_allowed(self):
        mean = r"\bar{X}_{n+1}=\bar{X}_n+\bar{b}_n,\quad "
        q = r"G_{\mu,n,b}=0,\quad Q_n^{(1)}=\mathbb{E}_n[G_nG_n^\top],\quad "
        centered = r"\Sigma_n=Q_n^{(1)}-\bar{b}_n\bar{b}_n^\top-A_nP_nA_n^\top"
        self.check_pair("V0251", "Step10", "COV_CENTER", mean + q + centered,
                        mean + q.replace("G_nG_n", "(G_n+d_n)(G_n+d_n)") + centered)
        self.check_pair("V0239", "Step10", "COV_CENTER",
                        mean + r"Q_{\mu a,n}^{(1)}=0,\quad" + centered,
                        mean.replace("=", "=L") + q + centered)
        self.check_pair("V0254", "Step10", "COV_CENTER",
                        mean + r"\widetilde{Y}_{\mu,n,b}=0, \quad Q_n^{(1)}="
                        r"\bar{b}_n\bar{b}_n^\top+\frac{1}{B}\sum_{b,c=1}^B"
                        r"\Cov(\widetilde{Y}_{n,b},\widetilde{Y}_{n,c}),\quad " + centered,
                        r"V'=LVL^\top+L\Cov(X,G)+\Cov(G,X)L^\top+\Cov(G)")
        self.check_pair("V0250", "Step10", "D_TRACKING",
                        mean + r"\bar{b}_{\mu,n}=0.", mean.replace("=", "=L") + r"\bar{b}_{\mu,n}=0.")

    def test_add_identity_exactly_once(self):
        evolution = r"P_{n+1}=(I+A_n)P_n(I+A_n)^\top+\Sigma_n"
        for lhs, factor in [(r"A_{\mu\mu,n}", r"\eta_\mu"), (r"A_n^{\pi\pi}", r"\eta_\pi\lambda"),
                            (r"(A_n)_{\mu\mu}", r"\eta_\mu")]:
            full_map = lhs + "=(1-" + factor + ")I,"
            self.check_pair("V0229", "Step10", "DOUBLE_IDENTITY",
                            full_map + evolution, lhs + "=-" + factor + "I," + evolution)
            self.assertFalse(audit_text(self.catalog.get("V0229"), "Step10",
                                        full_map + evolution.replace("(I+A_n)", "A_n")))

    def test_drift_scale_and_field_variance(self):
        drift = r"\bar{b}_{w,n}=\frac{\eta_w}{B\sqrt{N}}\mathbb{E}_n[\rho_{n,1}\Delta_{n,1}]"
        self.check_pair("V0209", "Step10", "BATCH_MEAN", drift, drift.replace("B", ""))
        var = (r"P_n=\Cov(\sqrt{N}(X_n-\bar X_n)),\quad v_{\mu,n}(s)="
               r"\frac{\psi(s)^\top P_{\theta_\mu\theta_\mu,n}\psi(s)}{M}")
        self.check_pair("V0235", "Step10", "FIELD_SCALE", var, var.replace("{M}", "{MN}"))
        sign = (r"D_{\mu_n}=I-P_{\mu_n}^\top+\frac{11^\top}{S},\quad"
                r"\frac{\partial q_{\mu_n}}{\partial m_{\mu,n}}"
                r"=-D_{\mu_n}^{-1}(\partial P_{\mu_n})^\top q_{\mu_n}")
        self.check_pair("V0239", "Step10", "STATIONARY_SIGN", sign, sign.replace("=-D", "=D"))

    def test_micro_glossary_does_not_reintroduce_a_discounted_behavior_law(self):
        spec = self.catalog.get("V0253")
        for symbol in (r"q_{\mu_n}(s)", r"q_{\mu_{n}}", "q_mu_n"):
            meaning = "normalized behavior discounted state occupancy"
            row = {"symbol": symbol, "meaning": meaning}
            self.assertIn("BEHAVIOR_LAW", " ".join(audit_micro_symbols(spec, [row])))
            self.assertEqual([], audit_micro_symbols(spec, [
                {"symbol": symbol, "meaning": "stationary law, not discounted state occupancy"},
                {"symbol": r"d_{\pi_n,\gamma}", "meaning": "normalized discounted state occupancy"},
            ]))

    def test_stationary_law_and_state_coordinates(self):
        for law in (r"(I-\gamma P_{\mu_n}^\top)q_{\mu_n}=(1-\gamma)p_0",
                    r"q_{\mu_n}=(1-\gamma)p_0(I-\gamma P_{\mu_n})^{-1}",
                    r"q_{\mu_n}(s)=(1-\gamma)[p_0^\top(I-\gamma P_{\mu_n})^{-1}]_s",
                    r"q_{\mu_n}=(I-\gamma P_{\mu_n}^\top)^{-1}p_0"):
            self.check_pair("V0206", "Step10", "BEHAVIOR_LAW", law,
                            r"P_{\mu_n}^\top q_{\mu_n}=q_{\mu_n},\quad"
                            r"d_{\pi_n,\gamma}=(1-\gamma)p_0(I-\gamma P_{\pi_n})^{-1}")
        self.check_pair("V0241", "Step10", "WIDTH", "N=M=S=128", "N=M=10000, S=128")
        self.check_pair("V0225", "Step10", "WIDTH", r"D_{\mathrm{span}}=N+2M=3S",
                        r"D_{\mathrm{span}}=3S,\quad D=N+2M")
        variance = (r"P_n=\Cov(\sqrt{N}(X_n-\bar X_n)),\quad"
                    r"v_{\mu,n}=\sigma_\mu^2+\frac{\psi(s)^\top P_{\mu,\mu,n}\psi(s)}{M}")
        self.check_pair("V0203", "Step10", "FIELD_SCALE", variance, variance.replace("{M}", "{MN}"))

    def test_trace_and_quadrature(self):
        for index in ("n,b", "n,b,q"):
            t = r"F_{NEXT}=i_n(s_{IDX})+\gamma\rho_{IDX}F_{IDX}"
            t = t.replace("NEXT", index.replace("b", "b+1")).replace("IDX", index)
            self.check_pair("V0218", "Step08", "TRACE_NEXT", t, t.replace("s_", "s'_"))
        self.check_pair("V0199", "Step10", "INACTIVE_TRACE", r"\text{advance the trace in b}",
                        r"\text{Do not advance the trace.}\quad \tr(P_n)")
        self.check_pair("V0223", "Step11", "NGQ_SIZE", "Q=R", r"Q\ge 25600")
        q = r"q_*=\max(0.95,1-\tfrac{\ln2}{Q})"
        self.check_pair("V0248", "Step11", "NGQ_QUANTILE", q, q.replace("{Q}", "{R}"))

    def test_realized_reward_and_trace_start(self):
        for reward in (r"r_{n,b}", r"r(s_{n,b},a_{n,b},s'_{n,b})", "r(s,a,s')"):
            self.check_pair("V0199", "Micro", "REWARD_NEXT",
                            r"\Delta_{n,b}=r(s_{n,b},a_{n,b})+\gamma V(s')-V(s)",
                            r"\Delta_{n,b}=" + reward + r"+\gamma V(s')-V(s)")
        self.check_pair("V0199", "Micro", "REWARD_NEXT",
                        r"r_{n,b}=r(s,a)", r"r_{E1}=r(s,a),\quad r_{n,b}=r(s,a,s')")
        trace = r"F_{n,b+1}=i_n(s'_{n,b})+\gamma\rho_{n,b}F_{n,b},\quad"
        restart = r"F_{n,1}:=i_{n}(s_{n,1})"
        initial = r"F_{0,1}=i_0(s_{0,1}),\quad"
        carry = r"F_{n+1,1}=F_{n,B+1}"
        for bad in ("", "F_{n,1}=0", initial + carry):
            self.check_pair("V0255", "Micro", "TRACE_RESET", trace + bad, trace + restart)
        self.check_pair("V0218", "Micro", "TRACE_INIT", trace + carry, trace + initial + carry)
        self.check_pair("V0218", "Micro", "TRACE_CARRY", trace + initial + restart,
                        trace + initial + r"(s_{n+1,1},F_{n+1,1})=(s'_{n,B},F_{n,B+1})")

    def test_json_control_escapes_are_not_silently_normalized(self):
        for control in ("\rho", "\theta", "\begin", "\x00", "\x1f", "\x7f"):
            self.check_pair("V0211", "Step01", "TEX_ESCAPE", "x\n" + control + "_n",
                            "x\n" + r"\rho_n+\theta_n")
        self.check_pair("V0228", "Step07", "TEX_ESCAPE", r"&x\\\n&y", "&x\\\\\n&y")

    def test_sampled_td_is_explicit_in_wls_and_proofs(self):
        for language, hint in (("wls", '(* sampleReward *) "sampleReward"'),
                               ("coq", "(* sampleReward *)"), ("lean", "-- sampleReward\n")):
            self.check_pair("V0211", "Step02", "SAMPLED_TD",
                            hint + " wR * phis / sqrtN + gamma * vs - v",
                            "sampleReward + gamma * vs - v", language)
            self.assertFalse(audit_text(self.catalog.get("V0255"), "Step02", "u = v", language))
        self.check_pair("V0211", "Step02", "SAMPLED_TD", "sampleReward=wR*phi;",
                        "lhs=sampleReward+gamma*vnext-v;", "wls")

    def test_reference_to_the_foundation_in_a_proof_is_insufficient(self):
        spec = self.catalog.get("V0211")
        for language, module in (
            ("lean", "theorem main (x : ℝ) : GOAL := by\n  have extra := FGF_Z4\n  ring"),
            ("coq", "Theorem main : forall x : R, GOAL. Proof. pose FGF_Z4. ring. Qed."),
        ):
            def check(prop):
                return audit_proposition(spec, "Step01", "main", module.replace("GOAL", prop), language)
            self.assertTrue(check("x + 0 = x"))
            self.assertTrue(check("FGF_Z4 E L N M M X zero_sources4 = z"))
            mass = "sumN S (fun s => sumN S (fun i => p i * P i s)) = 1"
            join = " ∧ " if language == "lean" else " /\\ "
            base = "FGF_Z4 E L N M M X zero_sources4 = z" + join + mass
            self.assertTrue(check(base))
            self.assertTrue(check(base + join + "rho_compact_R s t u v = rho_expanded_tau_xi s t u v"))
            goal = base + join + "rho_from_densities a b s t c = rho_compact_R s t u v"
            self.assertFalse(check(goal))
            expanded = base + join + "gauss_pdf a s x / gauss_pdf b t x = t / s * exp z"
            self.assertFalse(check(expanded))
            binder = "∀ s, P s → " if language == "lean" else "forall s, P s -> "
            self.assertFalse(check(goal.replace(mass, binder + mass)))
            self.assertTrue(check(goal.replace("FGF_Z4", "FGF_Z")))
            self.assertTrue(check("(" + goal + ") " + ("→" if language == "lean" else "->") + " x + 0 = x"))

    def test_sample_reward_must_reach_the_required_equality(self):
        spec = self.catalog.get("V0199")
        for lang, src in (
            ("coq", "Definition Step03_dead := sampleReward.\nTheorem main (sampleReward : R) : "
                    "GOAL. Proof. ring. Qed."),
            ("lean", "def Step03_dead := sampleReward\ntheorem main (sampleReward : ℝ) : GOAL := by ring"),
        ):
            for step in ("Step02", "Step03"):
                self.assertTrue(audit_proposition(spec, step, "main", src.replace("GOAL", "x+0=x"), lang))
                for term in ("sampleReward", "Step03_dead"):
                    goal = f"{term} + x = x + {term}"
                    self.assertFalse(audit_proposition(spec, step, "main", src.replace("GOAL", goal), lang))

    def test_ngq_particle_bound_has_a_real_density_and_no_slack_assumption(self):
        spec = self.catalog.get("V0255")
        src = ("def Step09_weight (x : ℝ) := Real.exp x\n"
               "def Step09_rho (x : ℝ) := 5 / 4 * Step09_weight x\n"
               "theorem main (Q : ℕ) : sumN Q (fun q => w q * Step09_rho (u q)) ≤ C := by simp")
        def check(code):
            return audit_proposition(spec, "Step09", "main", code, "lean")
        self.assertFalse(check(src))
        self.assertTrue(check(src.replace("Step09_rho (u q)", "rho q")))
        self.assertTrue(check(src.replace("sumN", "sumOther")))
        self.assertTrue(check(src.replace("(Q : ℕ)", "(Q : ℕ) (hslack : 0 ≤ sumN Q slack)")))
        self.assertFalse(check(src.replace("Step09_rho (u q)", "rho_compact_R s t a b")))
        self.assertTrue(check(src.replace("(Q : ℕ)", "(Q : ℕ) (bound : ∀ q, Step09_rho (u q) ≤ C)")))
        self.assertTrue(check(src.replace(" ≤ C", " = C")))
        self.assertTrue(check(src.replace("sumN Q (fun q => w q * Step09_rho (u q)) ≤ C",
                                          "sumN Q w = 1 ∧ Real.exp xi ≤ C")))
        self.assertFalse(check(src.replace("(Q : ℕ)", "(Q : ℕ) (bound : ∀ q, |tau q| ≤ Btau)")))

    def test_particle_bound_cannot_be_moved_into_a_renamed_premise(self):
        spec = self.catalog.get("V0255")
        for lang, src, arrow, le in (
            ("coq", "Theorem main : BODY. Proof. exact proof. Qed.", "->", "<="),
            ("lean", "theorem main : BODY := by exact proof", "→", "≤"),
        ):
            ratio = "rho_compact_R sp sm (tau q) (xi q)"
            target = f"sumN Q (fun q => w q * {ratio}) {le} C"
            def check(premise):
                theorem = src.replace("BODY", f"({premise}) {arrow} {target}")
                return audit_proposition(spec, "Step09", "main", theorem, lang)
            self.assertTrue(check(target))
            self.assertTrue(check(f"{ratio} {le} C"))
            self.assertTrue(check(f"0 {le} sumN Q (fun q => w q * (C - {ratio}))"))
            self.assertFalse(check(f"0 {le} w q"))
            self.assertFalse(check(f"0 {le} {ratio}"))

    def test_both_routes_keep_the_two_time_contractions(self):
        for cid in ("V0199", "V0211", "V0231", "V0255"):
            spec = self.catalog.get(cid)
            split, saddle = build_dmft_step_contracts(spec)[5:7]
            self.assertIn(r"B Q=\sum_p C_p^{\beta\beta}", " ".join(split.structural_obligations))
            self.assertIn("step07_causal_response_support", saddle.required_wls_assertions)
            self.assertIn("m>n", " ".join(saddle.structural_obligations))
            for lang, source in (
                ("coq", "Theorem main : GOAL. Proof. intros. ring. Qed."),
                ("lean", "theorem main : GOAL := by ring"),
            ):
                def check(step, prop):
                    return audit_proposition(spec, step, "main", source.replace("GOAL", prop), lang)
                self.assertTrue(check("Step06", "sumN B S_traj_single_exponent = sumN B S_GA_expanded_RHS"))
                self.assertFalse(check("Step06", "sumN P (fun p => sumN P (A p)) = sumN P rhs"))
                self.assertTrue(check("Step07", "sumN N h = sumN S c"))
                pairing = "sumN A (fun a => sumN I (fun i => (L a i) * (U a i))) = 0"
                self.assertFalse(check("Step07", pairing))
                self.assertTrue(check("Step07", pairing.replace("(U a i)", "(U i a)")))

    def test_step07_pairing_must_depend_on_causal_support(self):
        validator = WolframStepValidator("")
        base = ('Umat={{0,u12},{0,0}}; LUmat={{v11,0},{v21,v22}};'
                'PairTrace=Tr[Dot[Transpose[LUmat],Umat]];'
                'Entry=Umat[[1,1]]*LUmat[[1,1]]+Umat[[1,2]]*LUmat[[1,2]]'
                '+Umat[[2,1]]*LUmat[[2,1]]+Umat[[2,2]]*LUmat[[2,2]];')
        for cid in ("V0201", "V0218"):
            def check(expr, pre=base):
                script = pre + 'AssertZero["step07_causal_response_support",Simplify[' + expr + ']];'
                return validator.verify_step_semantics(spec=self.catalog.get(cid), step_index=7,
                    step_code="Step07", conclusion_latex="", wls_code=script)
            for expr in ("Entry", "PairTrace", "Tr[Dot[Transpose[Umat],LUmat]]"):
                ok, reason = check(expr)
                self.assertTrue(ok, reason)
            for expr in ("PairTrace - Entry", "Umat[[1,2]]*LUmat[[1,2]]", "Tr[Dot[Umat,LUmat]]"):
                self.assertFalse(check(expr)[0], expr)
            self.assertFalse(check("PairTrace", base.replace("u12", "0"))[0])
            self.assertFalse(check("PairTrace", base.replace("v21", "u12"))[0])
            self.assertFalse(check("PairTrace", base.replace("v11,0", "v11,v12"))[0])

    def test_old_ngq_force_square_and_force_field_vanishing(self):
        bad = (r"Q_{\mathrm{tot},n}=Q_{ww,n}+Q_{\pi\pi,n}+2(Q_{w\pi,n}+Q_{w\mu,n}),\\"
               r"\mathcal{S}_{\mathrm{pair}}=\frac{1}{2}H_n^2+\frac{1}{2}Q_{\mathrm{tot},n}")
        self.check_pair("V0231", "Step06", "PATH_SPLIT", bad,
                        r"Q_{w\pi,n}^{(1)}=\mathbb E[F_w F_\pi],\quad Q_{w\pi,n}^{path}=0")
        self.check_pair("V0199", "Step07", "CAUSAL_PAIR",
                        r"U_{a,u,n}^*=\mathbb{E}_n^*[F_{a,n}h_{u,n}]=0",
                        r"U_{ai}^*=\langle\hat X_a\cdot X_i\rangle=0\quad(m\le n)")

    def test_path_split_independent_multiplier_and_gram_order(self):
        self.check_pair("V0209", "Step06", "PATH_SPLIT",
                        r"\mathcal{S}_{\mathrm{AC}}=-B\sum_z[\Lambda_{Q,z}:D/2]",
                        r"\mathcal{S}_{\mathrm{AC}}=-B\sum_z[Q_z:D/2]")
        for pair in (r"\langle\Lambda_H,H\rangle", r"\Lambda_U^{(z)}:U^{(z)}"):
            ac = r"\mathcal{S}_{\mathrm{AC}}=-B[" + pair + "]"
            self.check_pair("V0214", "Step06", "PATH_SPLIT", ac,
                            ac.replace(",H", ",h").replace(":U", ":u"))
        self.check_pair("V0209", "Step06", "PATH_SPLIT",
                        "Sthree /. {lqphi -> Qphi, lq12 -> Qpsi[[1,2]]};",
                        "Sthree /. {Qphi -> CbbPhi/Bbatch}; (* lqphi -> Qphi *)", "wls")
        for alias in ("LamQPhi = Qphi;", "LamQPsi := (Qpsi);", "Qphi = LambdaQPhi;",
                      "Sthree /. {LambdaQ :> Q};"):
            self.check_pair("V0257", "Step06", "PATH_SPLIT", alias,
                            'LamQPhi = {{l11,l12},{l21,l22}}; Qphi = QsumPhi/Bbatch; '
                            'Print["LamQPhi = Qphi"]; (* LamQPsi := Qpsi; *)', "wls")
        self.check_pair("V0206", "Step06", "PATH_SPLIT",
                        r"u_{z,ia}=\hat X_a^\top X_i,\quad U_z:C_{p,z}^{\beta\alpha}",
                        r"u_{z,ia}=\hat X_a^\top X_i,\quad U_z^\top:C_{p,z}^{\beta\alpha}")
        quadratic = (r"\mathcal{A}_z(s)=\sum_p J_p^{(z)}(s),\quad "
                     r"\sum_{z,p,s,t}K_z(s,t)\mathcal{A}_z(s)^{\top}\mathcal{A}_z(t)")
        self.check_pair("V0225", "Step06", "PATH_SPLIT", quadratic, quadratic.replace("z,p,s,t", "z,s,t"))

    def test_kernel_span_scaling_and_dimension(self):
        for table, row, width in (("Phi", "phi", "N"), ("Psi", "psi", "M")):
            rows = rf"\{table}_{{s}}=\frac{{\{row}(s)^{{\top}}}}{{\sqrt{{{width}}}}},\quad "
            gram = rf"K_{{\{row}}}=\frac{{1}}{{{width}}}\{table}\{table}^{{\top}}"
            self.check_pair("V0207", "Step07", "GRAM_WIDTH", rows + gram,
                            rf"\{table}_s=\{row}(s)^\top,\quad " + gram)
            self.check_pair("V0207", "Step07", "GRAM_WIDTH", rows + gram,
                            rows + gram.replace(rf"\frac{{1}}{{{width}}}", ""))
        charges = r"(c_{w,n},c_{\pi,n},c_{\mu,n})"
        self.check_pair("V0199", "Step07", "CHARGE_DIM",
                        r"\dim\operatorname{span}" + charges + "=3S", charges + r"\in\mathbb R^{3S}")
        for dim in (r"\dim", r"\dim\operatorname{span}"):
            self.check_pair("V0221", "Step07", "CHARGE_DIM",
                            dim + r"\{" + charges[1:-1] + r"\}=3S", r"\dim" + charges + "=3S")
        projection = (r"V_{w,n}(s)=\frac{w_n^{\top}\phi(s)}{\sqrt{N}},\quad "
                      r"V_{w,n}=K_\phi c_{w,n},\quad w_n=\sum_s c_{w,n}(s)\phi(s)")
        self.check_pair("V0228", "Step07", "GRAM_WIDTH", projection, projection + r"/\sqrt{N}")

    def test_path_split_against_signed_current_quadratic(self):
        # B=2 at two outer times. Pair exchange is valid only over the full
        # path, even for these scalar coordinates and a symmetric Gram.
        B, x, xhat, LH, LU, LQ = 2, 3, -2, 5, 11, 7
        alpha = (3, -1, 2, -3)
        beta = (-1, 4, -2, 1)
        path = range(len(alpha))
        def row(p, u, v):
            return sum(u[p] * (1+p*q+(p == q)) * v[q] for q in path)
        H, U, D = x*x, xhat*x, xhat*xhat
        Q = Fraction(sum(row(p, beta, beta) for p in path), B)
        pair = B * (LH*H + 2*LU*U + LQ*Q)
        ac = -B * (LH*H + 2*LU*U + D*Q)
        traj = -sum(H*row(p, alpha, alpha) + 2*U*row(p, beta, alpha)
                    + LQ*row(p, beta, beta) for p in path)
        current = [alpha[p]*x + beta[p]*xhat for p in path]
        self.assertEqual(pair + ac + traj, -sum(row(p, current, current) for p in path))
        self.assertNotEqual(row(0, beta, alpha), row(0, alpha, beta))
        self.assertNotEqual(B*Q, sum(beta[p]**2 * (2+p*p) for p in path))

    def test_centered_old_pair_expansion_retains_both_cross_products(self):
        spec = self.catalog.get("V0199")
        direct = ("Theorem main : forall etaPi etaMu l x y g h : R, "
                  "let a := (1-etaPi*l)*x + etaPi*l*y in "
                  "let b := etaMu*x + (1-etaMu)*y in "
                  "(a+g)*(b+h) = a*b+a*h+g*b+g*h. Proof. intros. ring. Qed.")
        def check(src, lang="coq"):
            return audit_proposition(spec, "Step10", "main", src, lang)
        self.assertFalse(check(direct))
        self.assertFalse(check(direct.replace("a*b+a*h+g*b+g*h", "h*g+b*g+h*a+b*a")))
        renamed = ("Theorem main : forall p q l x y xi zeta : R, "
                   "let u := (1-p*l)*x+p*l*y in let v := q*x+(1-q)*y in "
                   "(xi+u)*(v+zeta)=zeta*u+xi*v+v*u+zeta*xi. Proof. intros. ring. Qed.")
        self.assertFalse(check(renamed))
        self.assertFalse(check(renamed.replace("(1-p*l)*x+p*l*y", "x+p*l*(y-x)")
                               .replace("q*x+(1-q)*y", "y+q*(x-y)")))
        for drop in ("+xi*v", "+zeta*xi", "zeta*u+", "q*x+"):
            self.assertTrue(check(renamed.replace(drop, "")))
        for drop in ("+g*b", "+g*h", "+a*h"):
            self.assertTrue(check(direct.replace(drop, "")))
        self.assertTrue(check(direct.replace("etaMu*x", "x").replace("(1-etaMu)*y", "y")))
        helpers = ("def Step10_a := (1-eta_pi*l)*x+eta_pi*l*y\n"
                   "def Step10_b := eta_mu*x+(1-eta_mu)*y\n"
                   "theorem main : (Step10_a + g)*(Step10_b + h) = "
                   "Step10_a*Step10_b + Step10_a*h + g*Step10_b + g*h := by ring")
        self.assertFalse(check(helpers,"lean"))
        inline = (helpers.split("theorem")[1]
                  .replace("Step10_a", "((1-ηπ*l)*x+ηπ*l*y)")
                  .replace("Step10_b", "(ημ*x+(1-ημ)*y)"))
        self.assertFalse(check("theorem" + inline, "lean"))

    def test_residual_is_a_matrix_identity_in_both_proof_targets(self):
        for cid in ("V0203", "V0212", "V0220", "V0245"):
            contract = build_dmft_step_contracts(self.catalog.get(cid))[9]
            for target in (" ".join(contract.structural_obligations),
                           contract.coq_proof_goal_spec, contract.lean_proof_goal_spec):
                self.assertIn("D=N*C-P*J^T", target)
                self.assertIn("Sigma=N*W-J*P*J^T+L*D+D^T*L^T", target)
                self.assertIn("arbitrary dimension", target)
        trace = build_dmft_step_contracts(self.catalog.get("V0255"))[9]
        self.assertNotIn("D=N*C-P*J^T", trace.coq_proof_goal_spec)

    def test_response_defect_against_weighted_old_pair_forces(self):
        from sympy import Matrix, diag

        # Columns are raw, correlated draws. The behavior has zero direct
        # noise while its old value still covaries with the actor force.
        x = Matrix([[1, 2, -3, 1], [-1, 4, 1, 2], [3, 0, -2, 1]])
        g = Matrix([[4, -1, 2, 3], [2, 3, 1, -2], [0, 0, 0, 0]])
        w = Matrix([1, 2, 3, 4]) / 10
        cov = diag(*w) - w*w.T
        L = Matrix([[20, 0, 0], [0, 19, 1], [0, 2, 18]]) / 20
        J = Matrix([[3, 2, -1], [-1, 0, 3], [0, 0, 0]]) / 9
        N = 10_000
        P, C, W = N*x*cov*x.T, x*cov*g.T, g*cov*g.T
        d = N*C - P*J.T
        baseline = (L+J)*P*(L+J).T + N*W - J*P*J.T
        measured = N*(L*x+g)*cov*(L*x+g).T
        self.assertEqual(measured, baseline + L*d + d.T*L.T)
        self.assertNotEqual(measured, baseline)
        self.assertNotEqual(measured, baseline + L*d.T + d*L.T)

    def test_joint_density_normalization_and_score(self):
        self.check_pair("V0215", "Step01", "JOINT_PATH",
                        r"P_{\mu_n}(s'|s)\mu_n(a|s)", r"P(s'|s,a)\mu_n(a|s)")
        bridge = (r"\mathcal{P}_{n}^{\mathrm{bridge}}=p_0(s)\prod_{j=1}^B P_{\mu_n}(s'|s),\\"
                  r"\mathcal{P}_{n}=\mathcal{P}_{n}^{\mathrm{bridge}}\prod_{b=1}^B\mu_n(a|s)P(s'|s,a)")
        self.check_pair("V0250", "Step04", "JOINT_PATH", bridge,
                        bridge.replace(r"=\mathcal{P}_{n}^{\mathrm{bridge}}", "=p_0(s)"))
        d = r"d_{\pi_n,\gamma}=p_0+\gamma d_{\pi_n,\gamma}P_{\pi_n}"
        f = r",\quad f_n^*(s)=\frac{d_{\pi_n,\gamma}(s)}{q_{\mu_n}(s)}"
        scaled = d.replace("p_0", r"(1-\gamma)p_0")
        for factor in (r"f_n^*=(1-\gamma)d_{\pi_n,\gamma}/q_{\mu_n}",
                       r"f_n^*(s)=\frac{(1-\gamma)d_{\pi_n,\gamma}(s)}{q_{\mu_n}(s)}"):
            self.check_pair("V0252", "Step05", "OCCUPANCY", d + f, d + "," + factor)
            self.check_pair("V0252", "Step01", "OCCUPANCY", scaled + "," + factor, scaled + f)
        actor = r"G_{\pi,n}=\sum_{b=1}^{B}f_n^*(s)\rho_{n,b}\Delta_{n,b}\frac{\psi(s)}{\sqrt{M}}"
        self.check_pair("V0252", "Step01", "ACTOR_SCORE", actor,
                        actor.replace(r"\frac", r"\frac{R_{n,b}}{\sigma_\pi^2}\frac"))

    def test_markov_clock_and_continuous_actions(self):
        start = r"\theta_0^\pi=0,\quad s_{n+1,1}=s_{n,B+1},\quad s_{1,1}\sim p_0"
        self.check_pair("V0229", "Micro", "MARKOV_START", start, start.replace("{1,1}", "{0,1}"))
        for law in (r"\mu", r"\pi", r"\nu"):
            kernel = r"P_{X_n}(s'\mid s)=\sum_a X_n(a\mid s)P(s'\mid s,a)".replace("X", law)
            for stage, text in (("Micro", kernel), ("Step01", kernel), ("Step03", kernel.replace("'", r"^{\prime}"))):
                self.check_pair("V0229", stage, "ACTION_MEASURE", text,
                                text.replace(r"\sum_a", r"\int") + r"\,da")

    def test_two_equations_need_a_separator_within_one_slot(self):
        for left, right in (
            (r"s_{n,1}\sim p_0", r"\mu_n(a\mid s)=\mathcal{N}(a;m,\sigma^2)"),
            (r"P_{\pi_n}(s'|s)=\int\pi_n(a|s)P(s'|s,a)\dd a", r"s_{n,1}\sim p_0"),
            (r"m_{\mu,n}(s)=b_{\mu,n}+u/\sqrt{M}", r"\tau_{n,b}=m_{\mu,n}(s)-m_{\pi,n}(s)"),
            (r"\Delta_{n,b}=r_{n,b}-\frac{u}{\sqrt{N}}", r"a_{n,b}\sim\mu_n"),
        ):
            for sep in (",\n", r"\quad" + "\n", "\n\n", r"\\" + "\n"):
                self.check_pair("V0229", "Micro", "TEX_JOIN", left+"\n"+right, left+sep+right)
        joined = "\n".join([r"s_{n,1}\sim p_0", r"\mu_n(a\mid s)=g",
                            r"m_{\mu,n}(s)=u/\sqrt{M}", r"\tau_{n,b}=t"])
        issues = audit_text(self.catalog.get("V0229"), "Micro", joined)
        self.assertEqual(2, sum("TEX_JOIN" in issue for issue in issues))

    def test_locked_moments_and_operator_literals(self):
        spec = self.catalog.get("V0255")
        template = (ROOT / "src/templates/locked_macro_dmft_skeleton.py").read_text()
        for key in ("config_id", "dmft_route", "objective", "solver", "behavior", "sampling", "kc", "ka"):
            template = template.replace(f"__{key.upper()}__", getattr(spec, key))
        self.assertEqual([], _audit_implementation(spec, template, True))
        # A new job requires the current reducer. Signed replays accept exactly
        # the earlier reducer, with all other expressions still checked.
        import re
        previous = re.sub(r"(?ms)^    # BEGIN_ROOT_WEIGHT_RETRY\n.*?^    # END_ROOT_WEIGHT_RETRY\n", "", template)
        self.assertTrue(_audit_implementation(spec, previous, True))
        self.assertEqual([], _audit_implementation(spec, previous, True, approved=True))
        changed = previous.replace("1.0 - weights.square().sum()", "1.0")
        self.assertTrue(_audit_implementation(spec, changed, True, approved=True))
        for helper in ("_ngq_row_scale", "_ngq_scaled_norms", "_ngq_scaled_rms"):
            with self.subTest(helper=helper):
                missing = template.replace("def " + helper, "def stale_helper")
                issues = _audit_implementation(spec, missing, True)
                self.assertTrue(any("NGQ_MOMENTS" in e for e in issues))
        wrong = template.replace('BEHAVIOR_MODE = "D"', 'BEHAVIOR_MODE = "B"')
        wrong = wrong.replace("def _cramer_quenched_functional_moments", "def stale_moments")
        errors = _audit_implementation(spec, wrong, True)
        self.assertTrue(any("NGQ_MOMENTS" in e for e in errors))
        self.assertTrue(any("BEHAVIOR_MODE" in e for e in errors))

    def test_altered_checkpoint_or_proof_cannot_be_reused(self):
        spec = self.catalog.get("V0246")
        source = spec.default_output_dir(ROOT)
        if not source.exists():
            self.skipTest("Optional full example unavailable")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for pat in ("01*/*.*", "02*/*.*", "03*/coq/*.v", "03*/lean4/*.lean",
                        "03*/lean4/ActiveProof/*.lean", "04*/*_impl.py"):
                for path in source.glob(pat):
                    dest = root / path.relative_to(source)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(path, dest)
            # The original also sums a continuous action and unconditionally
            # declares the transient state marginal unequal to stationarity.
            historical = audit_alignment(spec.config_id, root)
            self.assertTrue(all(any(tag in issue for tag in ("SAMPLED_TD:", "TRACKING_COV:",
                                                            "CAUSAL_PAIR:", "PATH_SPLIT:", "CHARGE_DIM:",
                                                            "DENSITY_RATIO:", "ACTION_MEASURE:", "PATH_MARGINAL:"))
                                for issue in historical), historical)
            next(root.glob("02*/Step04*tex")).write_text("unverified replacement")
            next(root.glob("03*/lean4/ActiveProof/Step02.lean")).write_text("stale")
            next(root.glob("03*/coq/Step09.v")).unlink()
            errors = "\n".join(audit_alignment(spec.config_id, root))
            for expected in ("Step04 checkpoint", "Step02 Lean", "Step09.v"):
                self.assertIn(expected, errors)
