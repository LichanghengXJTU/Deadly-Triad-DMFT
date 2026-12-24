"""Presentation errors must surface before an expensive grid or supervisor request."""
import sys
from pathlib import Path
import unittest
root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'src'))
from core.config_catalog import ConfigCatalog
from validators.operator_alignment import audit_text
from validators.latex_pdf_validator import _keep_related_rows, audit_single_line_first_formatting


class MathDisplayTests(unittest.TestCase):
    def test_mixed_exponent_and_inline_delimiters(self):
        spec = ConfigCatalog(root / "data/linear_v_1584_configurations.tsv").get("V0230")
        wrong = r"&I=\exp[-\tfrac{1}{2}&H\text{ positive definite}.\\u^\top H^{-1}u]"
        right = r"&H\text{ positive definite}.\\&I=\exp[-\tfrac{1}{2}u^\top H^{-1}u]"
        self.assertIn("HST_EXPONENT:", " ".join(audit_text(spec, "Step08", wrong)))
        self.assertNotIn("HST_EXPONENT:", " ".join(audit_text(spec, "Step08", right)))
        for count, bad in ((2, False), (3, True)):
            raw = r"x=y" + "\\" * count + r"(s,a)\sim P"
            self.assertEqual("MATH_DELIMITER:" in " ".join(audit_text(spec, "Step05", raw)), bad)

    def test_group_independent_statements(self):
        self.assertTrue(audit_single_line_first_formatting(
            r"&H=G\\&x\in X\\&z\text{ uses the current state.}")[0])
        self.assertFalse(audit_single_line_first_formatting(r"&H=G\\&+x\\&+z")[0])

    def test_flatten_display_only(self):
        matrix = r"\begin{pmatrix}a&b\\c&d\end{pmatrix}"
        tex = r"\text{(M1)}\quad &\begin{aligned}&a=b\\&+c\end{aligned}" + "\\\\\n\n&K=" + matrix
        display = _keep_related_rows(tex)
        self.assertIn(matrix, display)
        self.assertNotIn("\n\n", display)
        self.assertIn(r"&a=b", display)
        self.assertIn(r"&+c", display)
