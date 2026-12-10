From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0033_ngq_step02_dirac_and_kesten_step :
  forall (Fcur rho Delta Ract sigpi kzero inext gam rhoc : R),
    (Fcur * (rho * Delta) +
       kzero * (rho * Delta * Ract / sigpi ^ 2) =
     Fcur * rho * Delta +
       kzero * rho * Delta * Ract / sigpi ^ 2) /\
    ((inext + gam * rhoc * Fcur) ^ 2 =
     inext ^ 2 + 2 * gam * inext * rhoc * Fcur +
       gam ^ 2 * rhoc ^ 2 * Fcur ^ 2).
Proof.
  intros Fcur rho Delta Ract sigpi kzero inext gam rhoc.
  repeat split.
  - unfold Rdiv. ring.
  - ring.
Qed.
