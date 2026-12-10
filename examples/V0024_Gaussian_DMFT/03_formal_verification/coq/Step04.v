From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0024_step04_gaussian_bilinear_expansion :
  forall (kvar jcurr g k11 k12 k13 k22 k23 k33 j1 j2 j3 : R),
    kvar <> 0 ->
    and
      (- (g * g) / (2 * kvar) - jcurr * g
         = - ((g + kvar * jcurr) * (g + kvar * jcurr)) / (2 * kvar)
           + (1 / 2) * kvar * jcurr * jcurr)
      (- (1 / 2) *
           (j1 * (k11 * j1 + k12 * j2 + k13 * j3) +
            j2 * (k12 * j1 + k22 * j2 + k23 * j3) +
            j3 * (k13 * j1 + k23 * j2 + k33 * j3))
         =
         - (1 / 2) * k11 * j1 * j1
         - k12 * j1 * j2
         - k13 * j1 * j3
         - (1 / 2) * k22 * j2 * j2
         - k23 * j2 * j3
         - (1 / 2) * k33 * j3 * j3).
Proof.
  intros kvar jcurr g k11 k12 k13 k22 k23 k33 j1 j2 j3 hk.
  split.
  - field; lra.
  - field; lra.
Qed.
