From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0034_ngq_step02_dirac_and_kesten_step :
  forall (Fcur fstar rho Delta Ract sigpi inext gamma rhoc : R),
    and
      (Fcur * (rho * Delta) - (Fcur * (rho * Delta)) +
         fstar * (rho * Delta) * Ract / sigpi ^ 2 -
         fstar * (rho * Delta) * Ract / sigpi ^ 2 = 0)
      ((inext + gamma * rhoc * Fcur) ^ 2 =
         inext ^ 2 + 2 * gamma * inext * rhoc * Fcur +
         gamma ^ 2 * rhoc ^ 2 * Fcur ^ 2).
Proof.
  intros Fcur fstar rho Delta Ract sigpi inext gamma rhoc.
  split.
  - set (x := fstar * (rho * Delta) * Ract / sigpi ^ 2).
    set (y := Fcur * (rho * Delta)).
    ring.
  - ring.
Qed.
