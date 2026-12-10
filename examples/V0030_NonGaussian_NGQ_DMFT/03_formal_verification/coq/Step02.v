From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0030_ngq_step02_dirac_and_kesten_step :
  forall (q d rho Delta Fcur Ract gamma inext sigpi : R),
    q <> 0 ->
    sigpi ^ 2 <> 0 ->
    ((((d / q) * (rho * Delta)) * q * sigpi ^ 2 +
      (Fcur * ((rho * Delta * Ract) / sigpi ^ 2)) * sigpi ^ 2)
      = (d * (rho * Delta) * sigpi ^ 2 + Fcur * rho * Delta * Ract))
    /\ (((inext + gamma * rho * Fcur) ^ 2)
      = (inext ^ 2 + 2 * gamma * inext * rho * Fcur +
         gamma ^ 2 * rho ^ 2 * Fcur ^ 2)).
Proof.
  intros q d rho Delta Fcur Ract gamma inext sigpi Hq Hs2.
  split.
  - assert (Hs : sigpi <> 0).
    { intro H. apply Hs2. rewrite H. ring. }
    assert (Hleft : ((d / q) * (rho * Delta)) * q = d * (rho * Delta)).
    { field; exact Hq. }
    assert (Hright : (Fcur * ((rho * Delta * Ract) / sigpi ^ 2)) * sigpi ^ 2 = Fcur * (rho * Delta * Ract)).
    { field; exact Hs. }
    rewrite Hleft.
    rewrite Hright.
    ring.
  - ring.
Qed.
