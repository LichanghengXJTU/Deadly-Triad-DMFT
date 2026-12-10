From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0005_step04_gaussian_bilinear_expansion :
  forall (kvar j g k11 k22 k33 k12 k13 k23 j1 j2 j3 : R),
    0 < kvar ->
    and
      (g ^ 2 / (2 * kvar) + j * g =
       (g + kvar * j) ^ 2 / (2 * kvar) - kvar * j ^ 2 / 2)
      ((- (1 / 2)) *
         (j1 * (k11 * j1 + k12 * j2 + k13 * j3) +
          j2 * (k12 * j1 + k22 * j2 + k23 * j3) +
          j3 * (k13 * j1 + k23 * j2 + k33 * j3)) =
       (- (1 / 2)) *
         (k11 * j1 ^ 2 + k22 * j2 ^ 2 + k33 * j3 ^ 2 +
          2 * k12 * j1 * j2 + 2 * k13 * j1 * j3 +
          2 * k23 * j2 * j3)).
Proof.
  intros.
  split.
  - field; lra.
  - replace
      (j1 * (k11 * j1 + k12 * j2 + k13 * j3) +
       j2 * (k12 * j1 + k22 * j2 + k23 * j3) +
       j3 * (k13 * j1 + k23 * j2 + k33 * j3))
      with
      (k11 * j1 ^ 2 + k22 * j2 ^ 2 + k33 * j3 ^ 2 +
       2 * k12 * j1 * j2 + 2 * k13 * j1 * j3 +
       2 * k23 * j2 * j3) by ring.
    reflexivity.
Qed.
