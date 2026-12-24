"""Regression tests for the tracked Gaussian and NGQ closure and publication gates."""
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))
sys.path.insert(0, str(REPO / "scripts"))
from core.config_catalog import ConfigCatalog
from core.manual_review import SECTIONS, check_notes
from promote_revision import swap
from validators.operator_alignment import audit_text


class ClosureTests(unittest.TestCase):
    def setUp(self):
        self.cat = ConfigCatalog(REPO / "data/linear_v_1584_configurations.tsv")

    def check(self, num, step, text, match=None):
        issues = audit_text(self.cat.get(str(num)), "Step%02d" % step, text, "tex")
        if match:
            self.assertIn(match, str(issues))
        else:
            self.assertFalse(issues)

    def test_field_vs_path(self):
        self.check(226, 8, r"\Phi_n\mid X_n,(s_{n,b},a_{n,b},s'_{n,b})\sim\mathcal{N}(\mu_n,C_n),"
                           r"C_n=w_n^\top w_n/N", "REALIZED_PATH")
        self.check(226, 8, r"Y=d+TX_n\sim\mathcal{N}(d+Tm_n,TV_nT^\top)")

    def test_gram(self):
        self.check(226, 8, r"Q_{ac,n}^*=u K_{ac}(s,t),\quad D_{ac}=Q_{ac,n}^*K_{ac}", "GRAM_TWICE")
        self.check(226, 8, r"D_{ac}=\operatorname{Cov}(G_a,G_c\mid X_n,s_1)")

    def test_conditional_importance(self):
        self.check(210, 9, r"\mathbb{E}[\rho^2\mid\tau]=A\exp(\frac{\tau^2}{h-2v})", "CONDITIONAL_MOMENT")
        self.check(210, 9, r"\mathbb{E}[\rho^2\mid\tau]=A\exp(\frac{\tau^2}{h})")
        self.check(210, 9, r"\operatorname{Var}(m_\pi-m_\mu)=C_{\pi\pi}+C_{\mu\mu}", "GAP_CROSS")
        self.check(210, 9, r"\operatorname{Var}(m_\pi-m_\mu)=C_{\pi\pi}+C_{\mu\mu}-2C_{\pi\mu}")

    def test_ngq(self):
        self.check(255, 11, r"\lVert(c_{w,n,q},c_{\pi,n,q},c_{\mu,n,q})\rVert_2", "NGQ_WEIGHT")
        self.check(255, 11, r"\lVert c_{w,n,q}\rVert_{K_\phi},\quad q_*=\max(0.95,1-\ln 2/R)")

    def test_coverage_is_independent_of_error_size(self):
        evidence = dict(cells=list(range(104)))
        receipt = dict(notes=dict.fromkeys(SECTIONS, "observations"))
        check_notes(receipt, evidence)
        evidence["cells"].pop()
        with self.assertRaises(ValueError):
            check_notes(receipt, evidence)

    def test_restore_all_after_partial_move(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pairs = []
            for name in ("V0205", "V0210"):
                dest = root / name
                dest.mkdir()
                (dest / "old").touch()
                pairs.append((root / ("new" + name), dest))
            pairs[0][0].mkdir()
            with self.assertRaises(FileNotFoundError):
                swap(pairs, root / "backup")
            for _, dest in pairs:
                self.assertTrue((dest / "old").exists())
            self.assertTrue(pairs[0][0].is_dir())
