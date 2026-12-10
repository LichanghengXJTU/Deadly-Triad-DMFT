From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0040_ngq_step08_functional_measure_pushforward :
  (forall (Vww Vweta Vetaw Vetaeta q1 q2 : R),
      Vww * Vetaeta - Vweta * Vetaw <> 0 ->
      (Vww * Vetaeta - Vweta * Vetaw) *
        (((Vetaeta * q1 - Vweta * q2) /
            (Vww * Vetaeta - Vweta * Vetaw)) * q1 +
         ((- Vetaw * q1 + Vww * q2) /
            (Vww * Vetaeta - Vweta * Vetaw)) * q2) =
      Vetaeta * q1 ^ 2 + Vww * q2 ^ 2 -
        Vweta * q1 * q2 - Vetaw * q1 * q2) /\
  (forall (w1 w2 w3 T11 T12 T21 T22 T31 T32 : R),
      w1 * T11 + w2 * T21 + w3 * T31 +
      (w1 * T12 + w2 * T22 + w3 * T32) +
      (w1 * (1 - T11 - T12) +
       w2 * (1 - T21 - T22) +
       w3 * (1 - T31 - T32)) =
      w1 + w2 + w3).
Proof.
  split.
  - intros Vww Vweta Vetaw Vetaeta q1 q2 Hdet.
    field; try assumption; try ring; try lra; try nra.
  - intros w1 w2 w3 T11 T12 T21 T22 T31 T32.
    ring.
Qed.
