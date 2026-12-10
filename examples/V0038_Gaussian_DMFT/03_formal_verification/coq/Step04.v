From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0038_step04_gaussian_bilinear_expansion :
  forall (K11 K12 K13 K14 K22 K23 K24 K33 K34 K44
          J1 J2 J3 J4 Kvar Jcurr : R),
    exp ((Rinv 2) * Kvar * Jcurr ^ 2 -
         (Rinv 2) *
         (J1 * (K11 * J1 + K12 * J2 + K13 * J3 + K14 * J4) +
          J2 * (K12 * J1 + K22 * J2 + K23 * J3 + K24 * J4) +
          J3 * (K13 * J1 + K23 * J2 + K33 * J3 + K34 * J4) +
          J4 * (K14 * J1 + K24 * J2 + K34 * J3 + K44 * J4)))
    =
    exp ((Rinv 2) * Kvar * Jcurr ^ 2 -
         (Rinv 2) *
         (K11 * J1 ^ 2 + K22 * J2 ^ 2 + K33 * J3 ^ 2 + K44 * J4 ^ 2 +
          2 * K12 * J1 * J2 + 2 * K13 * J1 * J3 + 2 * K14 * J1 * J4 +
          2 * K23 * J2 * J3 + 2 * K24 * J2 * J4 + 2 * K34 * J3 * J4)).
Proof.
  intros.
  apply f_equal.
  ring.
Qed.
