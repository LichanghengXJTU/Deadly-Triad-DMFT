"""The local pair test checks arithmetic and indices independently of predictive accuracy."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.config_catalog import ConfigCatalog
from validators.code_validator import ComputeCodeValidator

SOLVER = """
import torch
def solve(**kwargs):
    eye = torch.eye(128, dtype=torch.float64)
    ck = dict(cbar=eye[0] * scale, Vc=eye * scale,
              sector_names=['w'], sector_gram_roles=['phi'])
    return dict(checkpoints={step:ck}, K_phi=eye, K_psi=eye, solver_backend='fixture')
"""


class MeasurementTest(unittest.TestCase):
    def test_comparison_only(self):
        spec = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv").get("V0001")
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / "micro_mc_impl.py").write_text(SOLVER + """
step, scale = 6, 1.0
run_micro_mc_condition = solve
""")
            for step, scale, ok in ((6, "101.0", True), (6, "float('inf')", False), (5, "1.0", False)):
                with self.subTest(step=step, scale=scale):
                    (folder / "macro_dmft_impl.py").write_text(SOLVER + f"""
step, scale = {step}, {scale}
run_macro_dmft_condition = solve
""")
                    passed, log = ComputeCodeValidator(sys.executable).run_cross_module_consistency_gate(folder, spec)
                    self.assertIs(passed, ok, log)
                    if ok:
                        self.assertIn("dyn=10000.00%,noise=10000.00%", log)
