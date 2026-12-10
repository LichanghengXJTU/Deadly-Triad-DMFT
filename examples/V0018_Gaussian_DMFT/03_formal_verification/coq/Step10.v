From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0018_step10_closed_macro_evolution_and_symmetry :
  forall (B P A Q b : R),
    B <> 0 ->
    (P + P * A + A * P + (1 / B) * (Q - b * b)
       + ((B - 1) / B) * (A * P * A)
     =
     (1 + A) * P * (1 + A)
       + (1 / B) * (Q - b * b - A * P * A)) /\
  (forall (p0 p1 m0 m1 W0 W1 : R),
     p0 + p1 = 1 ->
     p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2)
       + p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
     =
     p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2)
       - (p0 * m0 + p1 * m1) ^ 2) /\
  (forall (Bc c_start c_end h_step : R),
     c_end = c_start + Bc * h_step ->
     c_start + (Bc + 1) * h_step = c_end + h_step) /\
  (forall (Phi V Psi : R),
     (Phi * V * Psi) ^ 2 =
     (Phi * Phi) * V * (Psi * Psi) * V).
Proof.
  intros B P A Q b HB.
  split.
  - replace ((B - 1) / B) with (1 - 1 / B) by (field; lra).
    ring.
  - split.
    + intros p0 p1 m0 m1 W0 W1 Hp.
      assert (Hp' : p0 = 1 - p1) by lra.
      rewrite Hp'.
      ring.
    + split.
      * intros Bc c_start c_end h_step Hbridge.
        rewrite Hbridge.
        ring.
      * intros Phi V Psi.
        ring.
Qed.
