From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0020_ngq_step08_functional_measure_pushforward :
  (forall a b c : R,
     (a * c + b * (- b) = a * c - b ^ 2) /\
     (a * (- b) + b * a = 0) /\
     (b * c + c * (- b) = 0) /\
     (b * (- b) + c * a = a * c - b ^ 2))
  /\
  (forall a b c x y : R,
     a * c - b ^ 2 <> 0 ->
     (1 / (a * c - b ^ 2)) *
       (c * x * x + (- b) * x * y + (- b) * y * x + a * y * y)
     = (c * x ^ 2 - 2 * b * x * y + a * y ^ 2) /
       (a * c - b ^ 2))
  /\
  (forall p q r u v s t : R,
     p * (q + r + (1 - q - r)) * (s + (1 - s)) +
     (1 - p) * (u + v + (1 - u - v)) * (t + (1 - t)) = 1).
Proof.
  split.
  - intros a b c.
    repeat split; ring.
  - split.
    + intros a b c x y Hdet.
      replace (c * x * x + (- b) * x * y + (- b) * y * x + a * y * y)
        with (c * x ^ 2 - 2 * b * x * y + a * y ^ 2) by ring.
      field; try exact Hdet.
    + intros p q r u v s t.
      ring.
Qed.
