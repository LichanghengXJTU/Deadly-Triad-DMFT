From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0025_ngq_step02_dirac_and_kesten_step :
  forall (rho Delta x Fcur Ract sig_pi2 i gamma F : R),
    0 < sig_pi2 ->
    (((1 + x / 2) * (rho * Delta) -
       (rho * Delta + x * rho * Delta / 2)) +
      (Fcur * (rho * Delta * Ract / sig_pi2) -
       Fcur * rho * Delta * Ract / sig_pi2) = 0) /\
    ((i + gamma * rho * F) ^ 2 =
       i ^ 2 + 2 * gamma * i * rho * F +
       gamma ^ 2 * rho ^ 2 * F ^ 2).
Proof.
  intros rho Delta x Fcur Ract sig_pi2 i gamma F Hsig.
  split.
  - field; lra.
  - ring.
Qed.
