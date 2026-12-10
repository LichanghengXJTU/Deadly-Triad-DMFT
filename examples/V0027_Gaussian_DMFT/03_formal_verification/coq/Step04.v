From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
Open Scope R_scope.

Theorem v0027_step04_gaussian_bilinear_expansion :
  forall (Kv J g : R)
         (K11 K12 K13 K22 K23 K33 J1 J2 J3 : R),
    0 < Kv ->
    and
      ( - (g ^ 2 / (2 * Kv)) - J * g =
        - ((g + Kv * J) ^ 2 / (2 * Kv)) + (1 / 2) * Kv * J ^ 2 )
      ( (- (1 / 2)) *
          (J1 * K11 * J1 + J1 * K12 * J2 + J1 * K13 * J3 +
           J2 * K12 * J1 + J2 * K22 * J2 + J2 * K23 * J3 +
           J3 * K13 * J1 + J3 * K23 * J2 + J3 * K33 * J3)
        =
        ((- (1 / 2)) * J1 * K11 * J1)
          - J1 * K12 * J2 - J1 * K13 * J3
          - ((1 / 2) * J2 * K22 * J2)
          - J2 * K23 * J3
          - ((1 / 2) * J3 * K33 * J3) ).
Proof.
  intros.
  split.
  - field; lra.
  - field; lra.
Qed.
