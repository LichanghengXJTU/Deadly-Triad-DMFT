From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0017_step10_closed_macro_evolution_and_symmetry :
  forall (B P A Q b W0 W1 p0 p1 m0 m1 P00 P10
          f1 f2 g1 g2 v11 v12 v21 v22 : R),
    B <> 0 ->
    p0 * P00 + p1 * P10 <> 0 ->
    p0 + p1 = 1 ->
    (P + P * A + A * P + (1 / B) * (Q - b) + ((B - 1) / B) * (A * P * A)
       = (1 + A) * P * (1 + A) + (1 / B) * (Q - b - A * P * A)) /\
    (p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) ^ 2)
       + p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) ^ 2)
       = p0 * (W0 + m0 ^ 2) + p1 * (W1 + m1 ^ 2)
         - (p0 * m0 + p1 * m1) ^ 2) /\
    ((p0 * P00) / (p0 * P00 + p1 * P10)
       + (p1 * P10) / (p0 * P00 + p1 * P10) = 1) /\
    ((f1 * v11 * g1) ^ 2 + (f1 * v12 * g2) ^ 2
       + (f2 * v21 * g1) ^ 2 + (f2 * v22 * g2) ^ 2
       = f1 ^ 2 * (v11 ^ 2 * g1 ^ 2 + v12 ^ 2 * g2 ^ 2)
         + f2 ^ 2 * (v21 ^ 2 * g1 ^ 2 + v22 ^ 2 * g2 ^ 2)).
Proof.
  intros B P A Q b W0 W1 p0 p1 m0 m1 P00 P10
         f1 f2 g1 g2 v11 v12 v21 v22 HB Hden Hprob.
  repeat split.
  - field; lra.
  - replace p1 with (1 - p0) by lra.
    ring.
  - field; lra.
  - ring.
Qed.
