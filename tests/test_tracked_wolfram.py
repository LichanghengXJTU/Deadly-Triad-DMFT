"""Step 10 checks must certify the tracked covariance, including both cross terms."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from core.config_catalog import ConfigCatalog
from schemas.step_contracts import build_dmft_step_contracts
from validators.wolfram_validator import WolframStepValidator


TRACKING = """
DeclarePositive[Bbatch];
Lmat={{1-pull,pull},{rate,1-rate}};
Vmat={{v11,v12},{v12,v22}};
Cxg={{c11,c12},{c21,c22}};
Ddiag={{d11,d12},{d12,d22}};
Doff={{o11,o12},{o12,o22}};
Dgg=(Ddiag+(Bbatch-1)*Doff)/Bbatch;
Umat={{1-pull,pull,1,0},{rate,1-rate,0,1}};
joint={{v11,v12,c11,c12},{v12,v22,c21,c22},
       {c11,c21,Dgg[[1,1]],Dgg[[1,2]]},{c12,c22,Dgg[[2,1]],Dgg[[2,2]]}};
PnextForm1=Dot[Umat,joint,Transpose[Umat]];
PnextForm2=Dot[Lmat,Vmat,Transpose[Lmat]]+Dot[Lmat,Cxg]+Transpose[Dot[Lmat,Cxg]]+Dgg;
AssertZero["step10_batch_B_noise_equivalence",Simplify[PnextForm1-PnextForm2]];
AssertZero["step10_noise_matrix_symmetry",Simplify[Transpose[PnextForm2]-PnextForm2]];
online=Dot[Lmat,Vmat,Transpose[Lmat]]+Dot[Lmat,Cxg]+Transpose[Dot[Lmat,Cxg]]+Ddiag;
AssertZero["step10_online_B1_reduction",Simplify[(PnextForm2 /. {Bbatch -> 1})-online]];
p1=1-p0;
cbar=p0*m0+p1*m1;
phase1=p0*(w0+(m0-cbar)^2)+p1*(w1+(m1-cbar)^2);
phase2=p0*(w0+m0^2)+p1*(w1+m1^2)-cbar^2;
AssertZero["step10_total_covariance_law",Simplify[phase1-phase2]];
PhiM={{a1,a2,a3},{b1,b2,b3}};
PsiM={{p11,p12},{p21,p22}};
Pab=Dot[Transpose[PhiM],Cxg,PsiM];
physical=Tr[Dot[Pab,Transpose[Pab]]];
viaGram=Tr[Dot[PhiM,Transpose[PhiM],Cxg,PsiM,Transpose[PsiM],Transpose[Cxg]]];
AssertZero["step10_gram_frobenius_isometry",Simplify[physical-viaGram]];
"""


class TestTrackedWolfram(unittest.TestCase):
    def setUp(self):
        self.validator = WolframStepValidator("")
        self.catalog = ConfigCatalog(ROOT / "data/linear_v_1584_configurations.tsv")

    def check(self, script, cid="V0210"):
        return self.validator.verify_step_semantics(
            spec=self.catalog.get(cid), step_index=10, step_code="Step10",
            conclusion_latex="", wls_code=script)

    def test_replacement_is_structural_and_simultaneous(self):
        wrong = 'AssertZero["reciprocal",Simplify[(1/sp^2-1/h) /. {sp^2 -> h}]];'
        self.assertFalse(self.validator.verify_wls_script(wrong)[0])
        right = 'AssertZero["reciprocal",Simplify[(1/sp^2-1/h) /. {h -> sp^2}]];'
        self.assertTrue(self.validator.verify_wls_script(right)[0])
        simultaneous = 'AssertZero["once",Simplify[((x+y) /. {x -> y, y -> z})-(y+z)]];'
        self.assertTrue(self.validator.verify_wls_script(simultaneous)[0])

    def test_symbolic_batch_online_symmetry_and_gram(self):
        ok, reason, labels = self.validator.verify_wls_script(TRACKING)
        self.assertTrue(ok, reason)
        for cid in ("V0210", "V0229", "V0252"):
            contract = build_dmft_step_contracts(self.catalog.get(cid))[-1]
            self.assertEqual(set(labels), set(contract.required_wls_assertions))
            ok, reason = self.check(TRACKING, cid)
            self.assertTrue(ok, reason)
        ok, reason = self.check(TRACKING.replace("1-pull,pull", "1,0"), "V0133")
        self.assertTrue(ok, reason)

    def test_old_independent_batch_identity_does_not_certify_tracking(self):
        old = """
        DeclarePositive[Bbatch];
        Pmat={{p11,p12},{p12,p22}};
        Amat={{a11,a12},{a21,a22}};
        Imat={{1,0},{0,1}};
        Q1mat={{q11,q12},{q12,q22}};
        bbT={{b1*b1,b1*b2},{b1*b2,b2*b2}};
        APAt=Dot[Amat,Pmat,Transpose[Amat]];
        base=Pmat+Dot[Pmat,Transpose[Amat]]+Dot[Amat,Pmat];
        PnextForm1=base+(Q1mat-bbT)/Bbatch+((Bbatch-1)/Bbatch)*APAt;
        PnextForm2=Dot[Imat+Amat,Pmat,Transpose[Imat+Amat]]+(Q1mat-bbT-APAt)/Bbatch;
        AssertZero["step10_batch_B_noise_equivalence",Simplify[PnextForm1-PnextForm2]];
        AssertZero["step10_noise_matrix_symmetry",Simplify[Transpose[PnextForm2]-PnextForm2]];
        online=base+Q1mat-bbT;
        AssertZero["step10_online_B1_reduction",Simplify[(PnextForm2 /. {Bbatch -> 1})-online]];
        """
        ok, reason, _ = self.validator.verify_wls_script(old)
        self.assertTrue(ok, reason)
        ok, reason = self.check(old)
        self.assertFalse(ok)
        self.assertIn("Lmat", reason)

    def test_self_consistent_wrong_or_degenerate_matrices_are_rejected(self):
        for bad in (TRACKING.replace("c21", "c12"),
                    TRACKING.replace("1-pull,pull", "1,0"),
                    TRACKING.replace("1-rate", "2-rate"),
                    TRACKING.replace("(Ddiag+(Bbatch-1)*Doff)", "Ddiag"),
                    TRACKING.replace("step10_online_B1_reduction", "another_check")):
            ok, reason, _ = self.validator.verify_wls_script(bad)
            self.assertTrue(ok, reason)
            self.assertFalse(self.check(bad)[0])

    def test_fourier_phase_has_negative_quadratic_exponent(self):
        source = """
        DeclarePositive["varZ"];
        charZ=Integrate[(1/Sqrt[2*Pi*varZ])*Exp[-zz^2/(2*varZ)+I*zz*jj], {zz,-Infinity,Infinity}];
        AssertZero["step04_gaussian_characteristic",Simplify[charZ-Exp[-varZ*jj^2/2]]];
        """
        ok, reason, _ = self.validator.verify_wls_script(source)
        self.assertTrue(ok, reason)
        self.assertFalse(self.validator.verify_wls_script(source.replace("Exp[-varZ", "Exp[varZ"))[0])
