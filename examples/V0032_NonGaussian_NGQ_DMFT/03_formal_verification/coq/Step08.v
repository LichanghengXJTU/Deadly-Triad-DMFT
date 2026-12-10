From Coq Require Import Reals Lra Psatz.

Open Scope R_scope.

Theorem v0032_ngq_step08_functional_measure_pushforward :
  forall (kww koff kpp x y w1 w2 w3
          p11 p12 p21 p22 p31 p32 : R),
    kww * kpp - koff ^ 2 <> 0 ->
    ( (x * ((kpp * x - koff * y) / (kww * kpp - koff ^ 2))
       + y * ((- koff * x + kww * y) / (kww * kpp - koff ^ 2))) / 2
      = (kpp * x ^ 2 - 2 * koff * x * y + kww * y ^ 2)
        / (2 * (kww * kpp - koff ^ 2)) )
    /\ ( (p11 * w1 + p21 * w2 + p31 * w3)
       + (p12 * w1 + p22 * w2 + p32 * w3)
       + ((1 - p11 - p12) * w1
          + (1 - p21 - p22) * w2
          + (1 - p31 - p32) * w3)
       = w1 + w2 + w3 ).
Proof.
  intros.
  split.
  - field; nra.
  - ring.
Qed.
