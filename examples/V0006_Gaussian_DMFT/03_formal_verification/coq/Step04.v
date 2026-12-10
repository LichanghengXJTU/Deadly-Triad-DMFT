From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0006_step04_gaussian_bilinear_expansion :
  forall (kvar jcurr : R),
    0 < kvar ->
    (forall g : R,
       - (g ^ 2 / (2 * kvar)) - jcurr * g =
       - ((g + kvar * jcurr) ^ 2 / (2 * kvar)) +
         (1 / 2) * kvar * jcurr ^ 2)
    /\ (forall (J1 J2 J3 K11 K12 K13 K21 K22 K23 K31 K32 K33 : R),
       - (1 / 2) *
         (J1 * (K11 * J1 + K12 * J2 + K13 * J3) +
          J2 * (K21 * J1 + K22 * J2 + K23 * J3) +
          J3 * (K31 * J1 + K32 * J2 + K33 * J3)) =
       - (1 / 2) *
         (K11 * J1 ^ 2 + K22 * J2 ^ 2 + K33 * J3 ^ 2 +
          (K12 + K21) * J1 * J2 +
          (K13 + K31) * J1 * J3 +
          (K23 + K32) * J2 * J3)).
Proof.
  intros kvar jcurr Hk.
  split.
  - intros g.
    field; lra.
  - intros J1 J2 J3 K11 K12 K13 K21 K22 K23 K31 K32 K33.
    replace (J1 * (K11 * J1 + K12 * J2 + K13 * J3) +
             J2 * (K21 * J1 + K22 * J2 + K23 * J3) +
             J3 * (K31 * J1 + K32 * J2 + K33 * J3))
      with (K11 * J1 ^ 2 + K22 * J2 ^ 2 + K33 * J3 ^ 2 +
            (K12 + K21) * J1 * J2 +
            (K13 + K31) * J1 * J3 +
            (K23 + K32) * J2 * J3) by ring.
    reflexivity.
Qed.
