From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0037_step04_gaussian_bilinear_expansion :
  forall (j1 j2 j3 j4 k11 k12 k13 k14 k21 k22 k23 k24
          k31 k32 k33 k34 k41 k42 k43 k44 kv j : R),
    and
      (- (1 / 2) *
        (j1 * (k11 * j1 + k12 * j2 + k13 * j3 + k14 * j4) +
         j2 * (k21 * j1 + k22 * j2 + k23 * j3 + k24 * j4) +
         j3 * (k31 * j1 + k32 * j2 + k33 * j3 + k34 * j4) +
         j4 * (k41 * j1 + k42 * j2 + k43 * j3 + k44 * j4))
       =
       - (1 / 2) * k11 * j1 ^ 2
       - (1 / 2) * k22 * j2 ^ 2
       - (1 / 2) * k33 * j3 ^ 2
       - (1 / 2) * k44 * j4 ^ 2
       - (1 / 2) * (k12 + k21) * j1 * j2
       - (1 / 2) * (k13 + k31) * j1 * j3
       - (1 / 2) * (k14 + k41) * j1 * j4
       - (1 / 2) * (k23 + k32) * j2 * j3
       - (1 / 2) * (k24 + k42) * j2 * j4
       - (1 / 2) * (k34 + k43) * j3 * j4)
      (exp (- (1 / 2) * kv * j ^ 2) * exp ((1 / 2) * kv * j ^ 2) = 1).
Proof.
  intros j1 j2 j3 j4 k11 k12 k13 k14 k21 k22 k23 k24
         k31 k32 k33 k34 k41 k42 k43 k44 kv j.
  split.
  - field; lra.
  - rewrite <- exp_plus.
    replace (- (1 / 2) * kv * j ^ 2 + (1 / 2) * kv * j ^ 2) with 0 by (field; lra).
    rewrite exp_0.
    reflexivity.
Qed.
