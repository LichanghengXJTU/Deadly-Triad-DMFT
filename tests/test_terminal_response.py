"""Response indices count updates. State/source indices may include the endpoint."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from validators.dmft_structural_validator import DMFTStructuralValidator
from validators.operator_alignment import _catalog, _compact, audit_text, audit_transition
from validators.terminal_response import response_error


class TerminalResponseTest(unittest.TestCase):
    def pair(self, stage, bad, good, previous="", code="RESPONSE_RANGE"):
        def check(candidate):
            return response_error(stage, _compact(candidate), _compact(previous))
        self.assertIn(code, check(bad) or "")
        self.assertIsNone(check(good))
        spec = _catalog().get("V0227")
        for formula, expected in ((bad, True), (good, False)):
            issues = audit_text(spec, stage, formula)
            issues += audit_transition(spec, stage, previous or "H=h", formula)
            self.assertEqual(sum(code + ":" in e for e in issues), int(expected))

    def test_0252_explicit_active_path(self):
        old = (r"X_n^{\mathrm{act}}=(w_n,\theta_n^\pi),\quad "
               r"\widehat{X}_n^{\mathrm{act}}=(\widehat{w}_n,\widehat{\theta}_n^\pi),\quad n=0,\ldots,L.\\"
               r"\Phi_J=\sum_{n=0}^{L}J_n^\top X_n,\quad "
               r"A=\sum_{n=0}^{L-1}\widehat{X}_n^\top(X_{n+1}-F_n),\\"
               r"\mathcal D\widehat X^{\mathrm{act}}=\prod_{n=0}^{L-1}d\widehat X_n/(2\pi)^d")
        self.pair("Step01", old, old.replace("L.", "L-1.").replace(
            r"\quad \widehat{X}_n", r"\quad n=0,\ldots,L,\quad \widehat{X}_n"))
        self.assertIsNone(response_error("Step01", _compact(
            r"X_n=(w_n,\theta_n),\quad n=0,\ldots,L.\\"
            r"d\widehat{\Omega}_{0:L}=\prod_{n=0}^{L-1}d\hat X_n,\quad "
            r"\sum_{n=0}^LJ_n^\top X_n,\quad\sum_{n=0}^{L-1}G_n")))

    def test_0220_common_domain_vs_current_subset(self):
        old = (r"U_{ai}=\widehat{X}_a^\top X_i,\quad "
               r"i,j,a,c\in\{w,\pi,\mu\}\times\{0,\ldots,L\}.")
        # A restriction in Step06 does not define the missing Step05 variable.
        subset = old.replace("L", "L-1") + r"\sum_{n=0}^LJ_n^\top X_n"
        self.assertIn("RESPONSE_RANGE", response_error("Step06", _compact(subset), _compact(old)))
        self.assertIsNone(response_error("Step06", _compact(subset), _compact(subset)))
        spec = _catalog().get("V0220")
        ok, reason = DMFTStructuralValidator().validate_math_step(
            spec=spec, step_index=6, step_code="Step06", prev_step_latex=old, conclusion_latex=subset)
        self.assertFalse(ok)
        self.assertIn("RESPONSE_RANGE:", reason)
        self.assertFalse(audit_transition(spec, "Step06", old, subset + r"\\ \hat X_L=0"))
        self.assertFalse(audit_transition(_catalog().get("V0067"), "Step06", old, subset))

    def test_0224_direct_sum_can_use_explicit_padding(self):
        old = (r"\ell\in\{0,\ldots,L\}.\quad\hat X_{(w,\ell)}=(\hat w_\ell,0),\quad "
               r"U_{ai}=\hat X_a\cdot X_i.")
        self.pair("Step06", old, old + r"\widehat X_{(a,L)}=0\quad\text{for padding}.")

    def test_0227_response_and_state_domains(self):
        old = (r"\mathcal{I}=\{w,\pi,\mu\}\times\{0,\ldots,L\},\quad i,j,a,c\in\mathcal{I};\\"
               r"U_{ai}=\widehat{X}_a\cdot X_i.")
        self.pair("Step06", old, old.replace(r"i,j,a,c\in\mathcal{I}",
            r"i,j\in\mathcal{I},\quad a,c\in\mathcal{I}_-"))
        split = (r"0\le m\le L,\quad i,j\in\mathcal{I}=\{w,\pi,\mu\}\times\{0,\ldots,L-1\},"
                 r"\quad a,c\in\mathcal{I}_-=\{w,\pi,\mu\}\times\{0,\ldots,L-1\};\\"
                 r"\sum_{a\in\mathcal{I}_-,i\in\mathcal{I}}\Lambda_{U,ai}U_{ai}=0")
        self.pair("Step07", split, split.replace("L-1", "L", 1), code="STATE_RANGE")
        self.assertIsNone(response_error("Step07", _compact(split.replace(r"m\le L", "m<L"))))

    def test_0256_state_and_primed_update_clock(self):
        old = (r"i=(r,m),\quad a=(r',m'),\quad r,r'\in\{w,\pi,\mu\},\quad "
               r"m,m'\in\{0,\ldots,L\};\quad U_{ai}=\hat X_a^\top X_i")
        self.pair("Step06", old, old.replace(r"m,m'\in\{0,\ldots,L\}",
            r"m\in\{0,\ldots,L\},\quad m'\in\{0,\ldots,L-1\}"))

    def test_0260_role_specific_response_sum_and_0242_neighbor_padding(self):
        old = (r"\mathcal{I}_\phi=\{(w,m):0\le m\le L\},\quad "
               r"J=\sum_{a\in\mathcal{I}_z}\beta_{p,a}(s)\hat X_a")
        self.pair("Step06", old, old + r"\quad\widehat X_{r,L}=0")
        self.pair("Step06", old, old.replace(r"a\in\mathcal{I}_z", r"a\in\mathcal{I}_z^-"))
        common = old.replace(r"\{(w,m):0\le m\le L\}", r"\{(w,m)\}_{m=0}^{L}")
        self.pair("Step06", r"H_{ij}=h_{ij}", r"\widehat X_{(r,L)}^z=0", previous=common)
        self.assertIsNone(response_error("Step06", _compact(common),
                                        _compact(r"\widehat X_{(\kappa,L)}=0")))
