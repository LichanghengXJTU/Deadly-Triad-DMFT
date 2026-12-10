From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0013_step10_closed_macro_evolution_and_symmetry :
  forall (P A Q1 Rbb B p0 p1 m0 m1 W0 W1 c_start h_step t phi v psi : R),
    B <> 0 ->
    p0 + p1 = 1 ->
    and
      ((P + P * A + A * P + (1 / B) * (Q1 - Rbb) +
        ((B - 1) / B) * (A * P * A))
        = ((1 + A) * P * (1 + A) +
          (1 / B) * (Q1 - Rbb - A * P * A)))
      (and
        ((p0 * (W0 + (m0 - (p0 * m0 + p1 * m1)) * (m0 - (p0 * m0 + p1 * m1))) +
          p1 * (W1 + (m1 - (p0 * m0 + p1 * m1)) * (m1 - (p0 * m0 + p1 * m1))))
          = (p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) -
            (p0 * m0 + p1 * m1) * (p0 * m0 + p1 * m1)))
        (and
          (((1 - t) * (c_start + h_step) + t * c_start)
            = (c_start + (1 - t) * h_step))
          (((phi * v * psi) * (phi * v * psi))
            = ((phi * phi) * v * (psi * psi) * v)))).
Proof.
  intros P A Q1 Rbb B p0 p1 m0 m1 W0 W1 c_start h_step t phi v psi HB Hp.
  repeat split.
  - field; try assumption; lra.
  - assert (Hp1 : p1 = 1 - p0) by lra.
    rewrite Hp1.
    ring.
  - ring.
  - ring.
Qed.
