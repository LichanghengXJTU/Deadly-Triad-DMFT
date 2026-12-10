From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0035_ngq_step02_dirac_and_kesten_step :
  forall (sigpi rho Delta Ract Ftr inext gamma Fcur : R),
    ((Ftr * (rho * Delta) - (Ftr * rho) * Delta)
       + sigpi ^ 2 *
         ((Ftr * (rho * Delta * Ract / sigpi ^ 2))
          - ((Ftr * rho) * Delta) * (Ract / sigpi ^ 2)) = 0)
    /\
    ((inext + gamma * rho * Fcur) ^ 2 =
       inext ^ 2 + 2 * gamma * inext * rho * Fcur
         + gamma ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros sigpi rho Delta Ract Ftr inext gamma Fcur.
  split.
  - unfold Rdiv. ring.
  - ring.
Qed.
