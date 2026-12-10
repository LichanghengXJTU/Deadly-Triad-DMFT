From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0023_step04_gaussian_bilinear_expansion :
  forall (K J g : R),
    0 < K ->
    exp (- (g ^ 2 / (2 * K)) - J * g) =
      exp (K * J ^ 2 / 2) * exp (- ((g + K * J) ^ 2 / (2 * K))) /\
    (forall (K11 K22 K33 K12 K13 K23 J1 J2 J3 : R),
      - (1 / 2) * (K11 * J1 ^ 2 + K22 * J2 ^ 2 + K33 * J3 ^ 2 +
        2 * K12 * J1 * J2 + 2 * K13 * J1 * J3 + 2 * K23 * J2 * J3) =
      - (1 / 2) * K11 * J1 ^ 2 - (1 / 2) * K22 * J2 ^ 2 -
      (1 / 2) * K33 * J3 ^ 2 - K12 * J1 * J2 - K13 * J1 * J3 -
      K23 * J2 * J3).
Proof.
  intros K J g HK.
  split.
  - rewrite <- exp_plus.
    f_equal.
    field; lra.
  - intros K11 K22 K33 K12 K13 K23 J1 J2 J3.
    field; lra.
Qed.
