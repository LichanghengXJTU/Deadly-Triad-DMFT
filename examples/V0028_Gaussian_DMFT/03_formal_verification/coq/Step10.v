From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0028_step10_closed_macro_evolution_and_symmetry :
  forall (u v P A Q b p0 p1 W0 W1 m0 m1 Bc c h phi V psi : R),
  v = 1 - u ->
  p1 = 1 - p0 ->
  (P + P * A + A * P + u * (Q - b) + v * (A * P * A)
   = (1 + A) * P * (1 + A) + u * (Q - b - A * P * A)) /\
  (p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2)
   + p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
   = p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2)
     - (p0 * m0 + p1 * m1) ^ 2) /\
  (Bc * c + (Bc - 1) * h = c + (Bc - 1) * (c + h)) /\
  ((phi * V * psi) ^ 2 = phi ^ 2 * V ^ 2 * psi ^ 2).
Proof.
  intros u v P A Q b p0 p1 W0 W1 m0 m1 Bc c h phi V psi Huv Hp.
  repeat split.
  - subst v. ring.
  - subst p1. ring.
  - ring.
  - ring.
Qed.
