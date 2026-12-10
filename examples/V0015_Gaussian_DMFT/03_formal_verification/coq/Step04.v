From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0015_step04_gaussian_bilinear_expansion :
  forall (K11 K22 K33 K44 K12 K13 K14 K23 K24 K34 : R)
         (J1 J2 J3 J4 : R),
    - ((1 / 2) *
       (K11 * (J1 * J1) + K22 * (J2 * J2) + K33 * (J3 * J3) + K44 * (J4 * J4) +
        2 * K12 * J1 * J2 + 2 * K13 * J1 * J3 + 2 * K14 * J1 * J4 +
        2 * K23 * J2 * J3 + 2 * K24 * J2 * J4 + 2 * K34 * J3 * J4))
    =
    - ((1 / 2) * K11 * (J1 * J1))
    - ((1 / 2) * K22 * (J2 * J2))
    - ((1 / 2) * K33 * (J3 * J3))
    - ((1 / 2) * K44 * (J4 * J4))
    - K12 * J1 * J2
    - K13 * J1 * J3
    - K14 * J1 * J4
    - K23 * J2 * J3
    - K24 * J2 * J4
    - K34 * J3 * J4.
Proof.
  intros.
  field; lra.
Qed.
