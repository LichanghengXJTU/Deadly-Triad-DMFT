"""A shared algebra error on both sides must fail the independent operator check."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from schemas.step_contracts import build_dmft_step_contracts
from validators.operator_alignment import _catalog
from validators.wolfram_validator import WolframStepValidator


SCRIPT = """
DeclarePositive["Bbatch","Mdim"];
gain = etapi*sumFpi/(Bbatch*Sqrt[Mdim]);
score = rho*Delt*Ract/sigpi^2;
AssertZero["step02_stochastic_force_scaling",Simplify[sigpi^2*score - rho*Delt*Ract]];
a = etapi*lambdaD;
pi = oldPi + a*(oldMu-oldPi) + gain;
mu = oldMu + etamu*(oldPi-oldMu);
bp = oldBiasPi + a*(oldBiasMu-oldBiasPi);
bm = oldBiasMu + etamu*(oldBiasPi-oldBiasMu);
lhs = {{pi,bp},{mu,bm}};
L = {{1-a,a},{etamu,1-etamu}};
rhs = Dot[L,{{oldPi,oldBiasPi},{oldMu,oldBiasMu}}] + {{gain,0},{0,0}};
AssertZero["step02_force_and_coupling_scaling",Simplify[lhs-rhs]];
"""


class BatchTrackingTest(unittest.TestCase):
    def verify(self, script):
        return WolframStepValidator("").verify_step_semantics(
            spec=_catalog().get("V0199"), step_index=2, step_code="Step02",
            conclusion_latex="", wls_code=script)

    def test_both_offset_and_coordinate(self):
        ok, diagnostic = self.verify(SCRIPT)
        self.assertTrue(ok, diagnostic)
        steps = build_dmft_step_contracts(_catalog().get("V0199"))
        self.assertIn("step02_stochastic_force_scaling", steps[1].required_wls_assertions)

    def test_same_extra_average_on_both_sides(self):
        wrong = SCRIPT.replace("a = etapi*lambdaD;", "a = etapi*lambdaD/Bbatch;")
        self.assertTrue(WolframStepValidator("").verify_wls_script(wrong)[0])
        self.assertFalse(self.verify(wrong)[0])

    def test_shared_spurious_bias_force(self):
        wrong = SCRIPT.replace("bp = oldBiasPi", "bp = gain + oldBiasPi").replace(
            "{{gain,0}", "{{gain,gain}")
        self.assertTrue(WolframStepValidator("").verify_wls_script(wrong)[0])
        self.assertFalse(self.verify(wrong)[0])

    def test_stochastic_identity_cannot_witness_coupling(self):
        wrong = SCRIPT.replace("lhs-rhs", "Bbatch*Sqrt[Mdim]*gain - etapi*sumFpi")
        self.assertFalse(self.verify(wrong)[0])
