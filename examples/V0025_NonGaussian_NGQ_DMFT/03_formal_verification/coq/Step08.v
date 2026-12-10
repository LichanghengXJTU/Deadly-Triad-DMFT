From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0025_ngq_step08_functional_measure_pushforward :
  and
    (forall (kww kwp kpp xw xp : R),
        kww * kpp - kwp * kwp <> 0 ->
        (1 / (kww * kpp - kwp * kwp)) *
          (xw * (kpp * xw - kwp * xp) +
           xp * (- kwp * xw + kww * xp))
        =
        (kpp * xw * xw - 2 * kwp * xw * xp + kww * xp * xp) /
          (kww * kpp - kwp * kwp))
    (forall (w1 w2 w3 p11 p12 p21 p22 p31 p32 : R),
        (w1 * p11 + w2 * p21 + w3 * (1 - p31 - p32)) +
        (w1 * p12 + w2 * p22 + w3 * p31) +
        (w1 * (1 - p11 - p12) + w2 * (1 - p21 - p22) + w3 * p32)
        =
        w1 + w2 + w3).
Proof.
  split.
  - intros kww kwp kpp xw xp HDelta.
    field; assumption.
  - intros w1 w2 w3 p11 p12 p21 p22 p31 p32.
    ring.
Qed.
