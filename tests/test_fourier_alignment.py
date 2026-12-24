"""Fourier and path-action errors previously found in tracked-policy derivations."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.config_catalog import ConfigCatalog
from validators.fourier_alignment import audit_fourier
from validators.operator_alignment import _compact


class FourierAlignmentTest(unittest.TestCase):
    catalog = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")

    def test_response_range_is_one_shorter_than_source_path(self):
        bad = (r"X_n=(w_n,\theta_n),\quad \hat X_n=(\hat w_n,\hat\theta_n),\quad n=0,\ldots,L,\\"
               r"Z[J]=\int\mathcal{D}\hat X\,\mathcal{D}X\exp\left("
               r"\sum_{n=0}^{L-1}i\hat X_n^\top(X_{n+1}-K_nX_n)+\sum_{n=0}^LJ_n^\top X_n\right)")
        fixed = bad.replace(r",\quad \hat X_n", r",\quad n=0,\ldots,L,\quad \hat X_n").replace(
            r",L,\\", r",L-1,\\")
        self.check_pair("V0203", "Step01", "RESPONSE_RANGE", bad, fixed)

    def check_pair(self, cid, stage, diagnostic, bad, good):
        spec = self.catalog.get(cid)
        errors = audit_fourier(spec, stage, _compact(bad))
        self.assertIn(diagnostic, [e.split(":")[0] for e in errors])
        self.assertEqual(audit_fourier(spec, stage, _compact(good)), [])
        self.assertEqual(audit_fourier(spec, "Step07", _compact(bad)), [])

    def test_integrated_identity(self):
        bad = r"1=\prod_{n=0}^{L-1}\delta^N(G^w_n)\,\delta^M(G^\pi_n)"
        self.check_pair("V0221", "Step02", "DIRAC_UNIT", bad,
                        bad.replace("1=", r"1=\int \mathcal{D}\ell\,"))
        bad = (r"1=\int\frac{\dd\hat{\Delta}_{n,b}}{2\pi}"
               r"e^{i\hat{\Delta}_{n,b}[\Delta_{n,b}-r_{n,b}]},")
        self.check_pair("V0235", "Step03", "DIRAC_UNIT", bad,
                        bad.replace(r"\int", r"\int\dd\Delta_{n,b}"))

    def test_global_delta_once_per_update(self):
        bad = (r"\delta^{(N)}(w_{n+1}-w_n-c_w\sum_{b=1}^{B}F_{n,b})\\"
               r"\prod_{n,b}\delta_{\tau}\delta_{\Delta}\delta_F\delta_w\delta_\pi\delta_\mu")
        good = bad.replace(r"\prod_{n,b}", r"\prod_n\delta_w\delta_\pi\delta_\mu\prod_b")
        self.check_pair("V0228", "Step02", "BATCH_DELTA", bad,
                        good.removesuffix(r"\delta_w\delta_\pi\delta_\mu"))

    def test_trace_slots(self):
        bad = (r"F_{0,1}=i_0(s_{0,1}),\quad F_{n+1,1}=F_{n,B+1}\\"
               r"\delta(F_{n,b+1}-i_n(s'_{n,b})-\gamma\rho_{n,b}F_{n,b})\\"
               r"\int\prod_{n=0}^{L-1}\prod_{b=1}^{B}\dd F_{n,b}\,\dd\Delta_{n,b}")
        self.check_pair("V0233", "Step02", "TRACE_MEASURE", bad,
                        bad.replace(r"\dd F_{n,b}", r"\dd F_{n,b+1}"))
        bad = (r"\sum_{b=1}^{B}(K_{n,b}^{(1)}+K_{n,b}^{(2)})\\"
               r"K_{n,b}^{(2)}=\hat F_{n,b}A_{n,b}+\hat F_n^{\mathrm{init}}(F_{n,1}-i_n(s_{n,1}))")
        self.check_pair("V0243", "Step03", "TRACE_RESET", bad,
                        bad.replace(r"+\hat F_n", r"+\delta_{b,1}\hat F_n"))

    def test_terminal_source(self):
        bad = (r"\sum_{n=0}^{L}J_n^\top X_n\\"
               r"\sum_{n=0}^{L}\hat{w}_n^\top(w_{n+1}-w_n)")
        self.check_pair("V0250", "Step03", "TERMINAL_UPDATE", bad,
                        bad.replace(r"^{L}\hat", r"^{L-1}\hat"))

    def test_learned_constraints_at_shared_nodes(self):
        bad = (r"\sum_{c=1}^{B+1}\hat{f}_{n,c}(f_{n,c}-1)\\"
               r"J_{n,b}^{\psi}=a-\frac{\hat{f}_{n,b}}{\sqrt{M}}\eta_n;\\"
               r"J_{n,b}^{\psi'}=a'-\frac{\hat{f}_{n,b+1}}{\sqrt{M}}\eta_n;\\"
               r"\sum_{b=1}^B[J_{n,b}^{\psi}\psi(s_{n,b})+J_{n,b}^{\psi'}\psi(s'_{n,b})]")
        self.check_pair("V0235", "Step03", "LEARNED_NODE", bad,
                        bad.replace("a'-", r"a'-\delta_{b,B}"))

    def test_primed_current(self):
        bad = (r"\mathcal J_{n,b}^{\phi'}=-\gamma\hat{\Delta}_{n,b}w_n/\sqrt N\\"
               r"J_{n,b}^{\phi\top}\phi(s_{n,b})+J_{n,b}^{\phi\top}\phi(s'_{n,b})")
        self.check_pair("V0237", "Step03", "SUCCESSOR_CURRENT", bad,
                        bad.replace(r"+J_{n,b}^{\phi", r"+J_{n,b}^{\phi'"))
        bad = r"\mathcal{J}_{n,b}^{\phi'}:-=-\gamma\hat{\Delta}_{n,b}w_n/\sqrt N"
        self.check_pair("V0233", "Step03", "CURRENT_ASSIGNMENT", bad, bad.replace(":-=", ":="))

    def test_phase_and_normalization(self):
        bad = r"\delta^d(Z)=\int_{\mathbb{R}^d}d^d\hat z\exp(\hat z^\top Z)"
        self.check_pair("V0241", "Step03", "FOURIER_PHASE", bad,
                        r"\delta^d(Z)=\int_{\mathbb{R}^d}\frac{d^d\hat z}{(2\pi)^d}\exp(i\hat z^\top Z)")
        bad = (r"\mathcal{D}\hat X=\prod_{n=0}^{L-1}[d\hat w_n d\hat\theta_n^\pi d\hat\theta_n^\mu]\\"
               r"\mathfrak{P}=\int\mathcal{D}\hat X\exp(i\sum_n S_n)")
        self.check_pair("V0252", "Step03", "FOURIER_MEASURE", bad,
                        bad.replace(r"=\prod", r"=(2\pi)^{-L(N+2M)}\prod"))
        self.check_pair("V0252", "Step03", "FOURIER_MEASURE", bad,
                        bad.replace(r"=\int", r"\propto\int"))

    def test_mixed_outer_product_reverses_indices(self):
        basis = r"J_p^z(s)=\sum_i\alpha_{p,i}^z(s)X_i^z+\sum_a\beta_{p,a}^z(s)\hat X_a^z\\"
        lhs = r"\sum_{p,p',s,t}\alpha_p^z(s)K_z(s,t)(\beta_{p'}^z(t))^\top"
        rhs = r"\sum_{p,p',s,t}\beta_p^z(s)K_z(s,t)(\alpha_{p'}^z(t))^\top"
        self.check_pair("V0236", "Step06", "MIXED_TRANSPOSE", basis + lhs + "=" + rhs,
                        basis + lhs + "=(" + rhs + r")^\top")

    def test_path_integral_retained(self):
        action = r"S_{tot}^{NGQ}=iS_{kin}^{NGQ}+\sum_{n=0}^LJ_n^\top X_n+S_{pair}^{NGQ}+\cdots\\"
        self.check_pair("V0253", "Step06", "PATH_MEASURE",
                        action + r"Z_{NGQ}[J]=\exp(S_{tot}^{NGQ})",
                        action + r"Z_{NGQ}[J]=\int d\nu\exp(S_{tot}^{NGQ})")
        self.check_pair("V0253", "Step06", "PATH_MEASURE",
                        action + r"\ln Z_{NGQ}[J]=S_{tot}^{NGQ}",
                        action + r"\ln Z_{NGQ}[J]=\ln\int d\nu\exp(S_{tot}^{NGQ})")

    def test_force_dual_stays_independent(self):
        bad = (r"S_{AC}^{(z)}=-B[\frac12\langle D,\Lambda_Q^{(z)}\rangle_F]\\"
               r"\Lambda_{Q,ac}^{(z)}=Q_{ac}^{(z)}")
        good = (r"S_{AC}^{(z)}=-B[\frac12\langle D,Q^{(z)}\rangle_F]\\"
                r"B Q_{ac}^{(z)}=\sum_p C_{p,ac}^{\beta\beta,z}")
        self.check_pair("V0257", "Step06", "PATH_SPLIT", bad, good)
