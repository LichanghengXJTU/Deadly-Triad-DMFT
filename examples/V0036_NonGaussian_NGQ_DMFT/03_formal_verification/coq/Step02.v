From Coq Require Import Reals Lra Psatz.

Open Scope R_scope.

Theorem v0036_ngq_step02_dirac_and_kesten_step :
  forall (rho Fcur feta sigpi Ract Delta gamma inext : R),
    sigpi <> 0 ->
    (Fcur * (rho * Delta) + feta * (rho * Delta * Ract / sigpi ^ 2)
      = (Fcur + feta * Ract / sigpi ^ 2) * (rho * Delta))
    /\ ((inext + gamma * rho * Fcur) ^ 2
        = inext ^ 2 + 2 * gamma * inext * rho * Fcur
          + gamma ^ 2 * rho ^ 2 * Fcur ^ 2).
Proof.
  intros rho Fcur feta sigpi Ract Delta gamma inext Hsig.
  split.
  - assert (Hsig2 : sigpi ^ 2 <> 0) by (intro Hsq; apply Hsig; nra).
    field; repeat split; try assumption; try lra; try nra.
  - ring.
Qed.
