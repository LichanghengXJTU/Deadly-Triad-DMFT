"""Proof coverage is local to the named master theorem."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from validators.coq_validator import CoqFormalValidator
from validators.lean_validator import LeanFormalValidator


class TestMasterCoverage(unittest.TestCase):
    required = ["v0209_step01_mass", "v0209_step10_moment"]
    name = "v0209_complete_dmft_derivation_certified"

    def check_scope(self, validator, before, header, valid, invalid, after):
        check = validator.audit_master_chain_step_coverage
        complete = before + header + valid + after
        for cid in ("V0209", ""):
            ok, reason = check(complete, self.required, cid)
            self.assertTrue(ok, reason)
        # Identifiers inside a separate certificate or a helper cannot
        # discharge obligations of this configuration.
        self.assertFalse(check(complete, self.required, "V0210")[0])
        self.assertFalse(check(before + after, self.required, "V0209")[0])
        self.assertFalse(check(before + header + after, self.required, "V0209")[0])
        for body in invalid:
            with self.subTest(body=body):
                ok, why = check(before + header + body + after, self.required, "V0209")
                self.assertFalse(ok, why)
                self.assertIn(self.required[1], why)

    def test_coq_first_proof_is_a_projection_lemma(self):
        before = ("Check @v0209_step10_moment.\n"
                  "Lemma trackedVisit : True. Proof. exact I. Qed.\n"
                  "Theorem trackedBatch : True. Proof. exact v0209_step10_moment. Qed.\n")
        header = f"Theorem {self.name} : True /\\ True.\n"
        valid = "Proof. exact (conj (@v0209_step01_mass) (@v0209_step10_moment)). Qed.\n"
        invalid = [
            "Proof. exact (conj v0209_step01_mass I). Qed.\n",
            "Proof. (* text (a * b) (* nested *) v0209_step10_moment *) "
            "exact (conj v0209_step01_mass I). Qed.\n",
            "Proof. idtac \"v0209_step10_moment\". exact (conj v0209_step01_mass I). Qed.\n",
            "Proof. exact (conj v0209_step01_mass v0209_step10_moment'). Qed.\n",
        ]
        after = "Lemma extra : True. Proof. exact v0209_step10_moment. Qed.\n"
        self.check_scope(CoqFormalValidator, before, header, valid, invalid, after)

    def test_lean_helpers_and_checks_outside_assignment(self):
        before = ("#check @v0209_step10_moment\n"
                  "theorem trackedVisit : True := by trivial\n"
                  "theorem trackedBatch : True := v0209_step10_moment\n")
        header = (f"theorem {self.name} :\n"
                  "  (let y := v0209_step10_moment; True) ∧ True := ")
        valid = "by\n  exact ⟨v0209_step01_mass, v0209_step10_moment⟩\n"
        invalid = [
            "by\n  exact ⟨v0209_step01_mass, trivial⟩\n",
            "by\n  /- /- nested -/ v0209_step10_moment -/\n"
            "  exact ⟨v0209_step01_mass, trivial⟩ -- v0209_step10_moment\n",
            "by\n  trace \"v0209_step10_moment\"\n  exact ⟨v0209_step01_mass, trivial⟩\n",
            "⟨v0209_step01_mass, v0209_step10_moment'⟩\n",
        ]
        after = ("theorem extra : True := v0209_step10_moment\n"
                 "#check v0209_step10_moment\nend V0209Cert\n")
        self.check_scope(LeanFormalValidator, before, header, valid, invalid, after)
