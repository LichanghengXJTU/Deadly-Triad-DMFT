From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0034_ngq_step10_frechet_covariance_evolution :
  forall (p : R) (z1 z2 d1 d2 : nat -> R) (i j : nat),
    (p * (z1 i + d1 i) + (1 - p) * (z2 i + d2 i)
      = (p * z1 i + (1 - p) * z2 i) + (p * d1 i + (1 - p) * d2 i)) /\
    (p * (((z1 i + d1 i) - ((p * z1 i + (1 - p) * z2 i) + (p * d1 i + (1 - p) * d2 i)))
          * ((z1 j + d1 j) - ((p * z1 j + (1 - p) * z2 j) + (p * d1 j + (1 - p) * d2 j))))
      + (1 - p) * (((z2 i + d2 i) - ((p * z1 i + (1 - p) * z2 i) + (p * d1 i + (1 - p) * d2 i)))
          * ((z2 j + d2 j) - ((p * z1 j + (1 - p) * z2 j) + (p * d1 j + (1 - p) * d2 j))))
      =
      (p * ((z1 i - (p * z1 i + (1 - p) * z2 i)) * (z1 j - (p * z1 j + (1 - p) * z2 j)))
        + (1 - p) * ((z2 i - (p * z1 i + (1 - p) * z2 i)) * (z2 j - (p * z1 j + (1 - p) * z2 j))))
      + (p * ((z1 i - (p * z1 i + (1 - p) * z2 i)) * (d1 j - (p * d1 j + (1 - p) * d2 j)))
        + (1 - p) * ((z2 i - (p * z1 i + (1 - p) * z2 i)) * (d2 j - (p * d1 j + (1 - p) * d2 j))))
      + (p * ((d1 i - (p * d1 i + (1 - p) * d2 i)) * (z1 j - (p * z1 j + (1 - p) * z2 j)))
        + (1 - p) * ((d2 i - (p * d1 i + (1 - p) * d2 i)) * (z2 j - (p * z1 j + (1 - p) * z2 j))))
      + (p * ((d1 i - (p * d1 i + (1 - p) * d2 i)) * (d1 j - (p * d1 j + (1 - p) * d2 j)))
        + (1 - p) * ((d2 i - (p * d1 i + (1 - p) * d2 i)) * (d2 j - (p * d1 j + (1 - p) * d2 j))))).
Proof.
  intros p z1 z2 d1 d2 i j.
  split.
  - ring.
  - ring.
Qed.
