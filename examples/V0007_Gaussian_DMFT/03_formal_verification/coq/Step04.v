From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0007_step04_gaussian_bilinear_expansion :
  forall (Kvar Jcurr g : R),
    0 < Kvar ->
    (- g^2 / (2 * Kvar) - Jcurr * g =
       - (g + Kvar * Jcurr)^2 / (2 * Kvar) + (1 / 2) * Kvar * Jcurr^2)
    /\
    (forall (k11 k12 k13 k22 k23 k33 J1 J2 J3 : R),
       - (1 / 2) *
         (J1 * (k11 * J1 + k12 * J2 + k13 * J3) +
          J2 * (k12 * J1 + k22 * J2 + k23 * J3) +
          J3 * (k13 * J1 + k23 * J2 + k33 * J3))
       =
       - (1 / 2) *
         (k11 * J1^2 + 2 * k12 * J1 * J2 + 2 * k13 * J1 * J3 +
          k22 * J2^2 + 2 * k23 * J2 * J3 + k33 * J3^2)).
Proof.
  intros Kvar Jcurr g HKvar.
  split.
  - field; lra.
  - intros k11 k12 k13 k22 k23 k33 J1 J2 J3.
    ring.
Qed.
