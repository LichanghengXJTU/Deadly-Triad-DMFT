From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0036_ngq_step08_functional_measure_pushforward :
  forall (a b d u1 u2 w2 t12 t22 : R),
    (a * d - b ^ 2 <> 0) ->
    ((u1 * ((d * u1 - b * u2) / (a * d - b ^ 2)) +
      u2 * ((- b * u1 + a * u2) / (a * d - b ^ 2))) =
     (d * u1 ^ 2 - 2 * b * u1 * u2 + a * u2 ^ 2) /
       (a * d - b ^ 2)) /\
    ((((1 - w2) * (1 - t12) + w2 * (1 - t22)) +
      ((1 - w2) * t12 + w2 * t22)) = 1).
Proof.
  intros a b d u1 u2 w2 t12 t22 Hdet.
  split.
  - field; try assumption; try lra; try nra.
  - ring.
Qed.
