From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0032_ngq_step02_dirac_and_kesten_step :
  forall (Fcur Gw Gpi iNext gamma rho : R),
    ((Fcur ^ 1 * Gw - Fcur * Gw) ^ 2 +
     (((1 : R) ^ 0 * Gpi) - 1 * Gpi) ^ 2 = 0) /\
    ((iNext + gamma * rho * Fcur) ^ 2 =
     iNext ^ 2 + 2 * gamma * iNext * rho * Fcur +
     gamma ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros Fcur Gw Gpi iNext gamma rho.
  split.
  - simpl. ring.
  - ring.
Qed.
