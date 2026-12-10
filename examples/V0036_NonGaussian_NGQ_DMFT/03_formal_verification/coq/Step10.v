From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0036_ngq_step10_frechet_covariance_evolution :
  forall (w1 w2 z1 z2 dz1 dz2 mZ mD : R),
    w1 + w2 = 1 ->
    mZ = w1 * z1 + w2 * z2 ->
    mD = w1 * dz1 + w2 * dz2 ->
    (w1 * (z1 + dz1) + w2 * (z2 + dz2) = mZ + mD) /\
    (w1 * (z1 + dz1 - (mZ + mD)) ^ 2 +
     w2 * (z2 + dz2 - (mZ + mD)) ^ 2 =
     (w1 * (z1 - mZ) ^ 2 + w2 * (z2 - mZ) ^ 2) +
     (w1 * (z1 - mZ) * (dz1 - mD) + w2 * (z2 - mZ) * (dz2 - mD)) +
     (w1 * (z1 - mZ) * (dz1 - mD) + w2 * (z2 - mZ) * (dz2 - mD)) +
     (w1 * (dz1 - mD) ^ 2 + w2 * (dz2 - mD) ^ 2)).
Proof.
  intros w1 w2 z1 z2 dz1 dz2 mZ mD Hsum HmZ HmD.
  split.
  - rewrite HmZ, HmD. ring.
  - ring.
Qed.
