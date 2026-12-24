"""Actual variable-binding errors and valid neighboring formulas."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from validators.operator_alignment import _catalog, audit_proposition, audit_text, audit_transition
from validators.dmft_structural_validator import DMFTStructuralValidator


class TestAdjacentFormulas(unittest.TestCase):
    def test_conditioning_must_restrict_the_full_path_at_every_step(self):
        spec = _catalog().get("V0242")
        broken = (r"Q_{n,k}^{\mathrm{bridge}}(s_{n,1:B+1}\mid s_{n,k}=s)="
                  r"\frac{p_0(s_{n,1})\prod_{b=1}^{B}P_{\mu_n}(s_{n,b+1}|s_{n,b})}"
                  r"{p_{n,k}^{\mathrm{traj}}(s)}")
        corrected = broken.replace("p_0", r"\mathbf{1}_{\{s_{n,k}=s\}}\,p_0")
        for stage in ("Step02", "Step03"):
            self.assertIn("BRIDGE_SUPPORT:", str(audit_text(spec, stage, broken)))
            self.assertFalse(audit_text(spec, stage, corrected))
        self.assertFalse(audit_text(spec, "Step03", broken.replace(
            "s_{n,1:B+1}", "s_{n,-k}")))

    def test_policy_block_size_depends_on_the_operand(self):
        spec = _catalog().get("V0203")
        two = (r"\mathbf{M}_n=\begin{pmatrix}1-\eta_\pi\lambda&\eta_\pi\lambda\\"
               r"\eta_\mu&1-\eta_\mu\end{pmatrix}")
        wrong = (two + r",\quad \mathbf{K}_n=\begin{pmatrix}I_N&0\\0&\mathbf{M}_n\end{pmatrix},"
                 r"\quad X_{n+1}=\mathbf{K}_n X_n+G_n,\quad X_n\in\mathbb{R}^{N+2M}.")
        self.assertIn("TRACKING_WIDTH:", str(audit_text(spec, "Step01", wrong)))
        self.assertFalse(audit_text(spec, "Step01", two + r", b_{n+1}=\mathbf{M}_n b_n."))
        self.assertFalse(audit_text(spec, "Step01", wrong.replace(
            r"0&\mathbf{M}_n", r"0&\mathbf{M}_n\otimes I_M")))

    def test_bridge_and_marginal_are_conditional_claims(self):
        spec = _catalog().get("V0240")
        bridge = (r"\mathbb{P}(s_{n,b}=s\mid s_{n,1}=u,s_{n,B+1}=v)="
                  r"\frac{P_{\mu_n}^{b-1}(u,s)P_{\mu_n}^{B+1-b}(s,v)}{P_{\mu_n}^B(u,v)}")
        self.assertIn("BRIDGE_POLICY:", str(audit_text(spec, "Step01", bridge)))
        self.assertFalse(audit_text(spec, "Step01", bridge.replace(r"\mid", r"\mid X_n,")))
        self.assertFalse(audit_text(spec, "Step01", r"\text{Given the frozen policy}" + bridge))
        reverse = r"P_{\mu_n}(s'\mid s)=\sum_a P(s'\mid s,a)\mu_n(a\mid s)"
        self.assertIn("ACTION_MEASURE:", str(audit_text(spec, "Step01", reverse)))
        self.assertFalse(audit_text(spec, "Step01", reverse.replace(r"\sum_a", r"\int") + r"\,da"))
        for wrong in (r"p_{n,b}^{\mathrm{traj}}\neq q_{\mu_{n}}", r"q_{\mu_n}^{\top}\neq p_{n,b}"):
            self.assertIn("PATH_MARGINAL:", str(audit_text(spec, "Step02", wrong)))
            self.assertFalse(audit_text(spec, "Step02", wrong + r"\quad\text{in general}"))
            self.assertFalse(audit_text(spec, "Step02", wrong.replace(r"\neq", "=")))

    def test_covariance_requires_an_independent_residual_and_conditional_pair(self):
        # Regression for the two separate cancellations in V0209 Step10.
        spec = _catalog().get("V0209")
        tracking = ("(forall etaPi etaMu a b g h : R, "
                    "(a+g)*(b+h)=a*b+a*h+g*b+g*h /\\ etaPi*etaMu=etaMu*etaPi)")
        circular = ("(forall (D i k : nat) (L J P Pnext : Mat), "
                    "let T := mat_add L J in "
                    "let residual := mat_sub Pnext (mat_mul D (mat_mul D T P) (mat_trans T)) in "
                    "Pnext i k = mat_mul D (mat_mul D T P) (mat_trans T) i k + residual i k)")
        rearranged = ("(forall B Q1 pair meanprod : R, 0 < B -> "
                      "(Q1-meanprod)/B+(1-1/B)*(pair-meanprod)=(Q1-pair)/B+(pair-meanprod))")
        unrelated = ("sumN S (fun t => sumN S (fun u => K s t * M s k * K k u * Q t u))"
                     " = frob_inner S P1 P2")
        direct = ("sumN R (fun a => sumN R (fun c => (p a * g a i) * (p c * g c k))) = "
                  "sumN R (fun a => p a * g a i) * sumN R (fun c => p c * g c k)")
        residual = ("let defect := mat_sub (mat_scale N C) (mat_mul D P (mat_trans J)) in "
                    "mat_add (mat_mul D L defect) (mat_mul D (mat_trans defect) (mat_trans L))"
                    " = correction")
        def check(extra):
            body = r" /\ ".join([tracking, circular, rearranged, unrelated, *extra])
            src = "Theorem main : " + body + ". Proof. intros. ring. Qed."
            return str(audit_proposition(spec, "Step10", "main", src, "coq"))
        self.assertIn("COV_RESIDUAL:", check([direct]))
        self.assertIn("IID_PAIR:", check([residual]))
        self.assertEqual("[]", check([direct, residual]))

    def test_integrated_local_constraints_are_not_applied_twice(self):
        spec = _catalog().get("V0212")
        local = r"\prod_{b=1}^B\mathcal{L}_{n,b}"
        prev = r"D_n^{tot}=\int_{\mathbb R^{4B}}d\Omega_n D_n^{param}" + local
        wrong = r"\int d\hat X\, e^{iS_n^F}=D_n^{tot}" + local
        self.assertIn("DIRAC_PRODUCT:", str(audit_transition(spec, "Step03", prev, wrong)))
        self.assertFalse(audit_transition(spec, "Step03", prev, wrong.replace("tot", "param")))
        self.assertFalse(audit_transition(spec, "Step03", prev.replace(r"\int", ""), wrong))
        self.assertFalse(audit_transition(spec, "Step03", prev, r"\int d\Omega_n D_n^{param}" + local + "=D_n^{tot}"))
        self.assertFalse(audit_transition(_catalog().get("V0067"), "Step03", prev, wrong))
        ok, message = DMFTStructuralValidator().validate_math_step(
            spec=spec, step_index=3, step_code="Step03", prev_step_latex=prev, conclusion_latex=wrong)
        self.assertFalse(ok)
        self.assertIn("DIRAC_PRODUCT:", message)

    def test_local_measure_binds_the_force(self):
        wrong = (r"J_n^{field}=\prod_{b=1}^B\int d\Delta_{n,b}\delta_{\Delta}^{n,b};"
                 r"F_{n,b}^w=c_w\rho_{n,b}\Delta_{n,b};G_n^w=\sum_{b=1}^BF_{n,b}^w;"
                 r"\delta_{w,n}=\delta(w_{n+1}-w_n-G_n^w);K_n^{param}=\delta_{w,n};"
                 r"Z[J]=\int dX K_n^{param}J_n^{field}")
        spec = _catalog().get("V0211")
        self.assertIn("FIELD_SCOPE:", str(audit_text(spec, "Step02", wrong)))
        self.assertFalse(audit_text(spec, "Step02", wrong.replace(r"\int d\Delta", r"d\Delta")))
        self.assertFalse(audit_text(spec, "Step02", wrong.replace("=c_w", "=0;g=c_w")))

    def test_single_path_products_and_saddle_averages(self):
        spec = _catalog().get("V0232")
        prev = r"h_{ij}=X_i^\top X_j,\quad u_{ai}=\widehat X_a^\top X_i,\quad H=h,\quad U=u"
        for x, idx in (("h", "{a,c}"), ("u", "{a,i}")):
            path = x + "_" + idx
            lhs = x.upper() + "_" + idx + "^{*}="
            bad = lhs + path + r"=\langle X_a^\top X_i\rangle"
            self.assertIn("SADDLE_MEAN:", str(audit_transition(spec, "Step07", prev, bad)))
            for rhs in (r"\langle " + path + r"\rangle", r"\bar " + path, path + "^*", r"E[" + path + "]"):
                self.assertFalse(audit_transition(spec, "Step07", prev, lhs + rhs))
            self.assertFalse(audit_transition(spec, "Step07", "", bad))
        path = r"\delta_\Lambda S_{tot}=0\forall\delta\Lambda\quad\Longrightarrow\quad H=h,\quad U=u,\quad Q=Q_F."
        dual = (r"B\Lambda_H^*=\langle C\rangle,\quad B\Lambda_U^*=\langle R\rangle,\quad\Lambda_Q^*=\langle D\rangle."
                r"S_{pair}^*=B(\frac12\Lambda_H^*:H^*+\Lambda_U^*:U^*+\frac12\Lambda_Q^*:Q^*)")
        self.assertIn("SADDLE_MEAN:", str(audit_transition(spec, "Step07", prev, path + dual)))
        self.assertFalse(audit_transition(spec, "Step07", prev, path + dual +
                                         r"H^*=\langle h\rangle, U^*=\langle u\rangle,Q^*=\langle Q_F\rangle"))
