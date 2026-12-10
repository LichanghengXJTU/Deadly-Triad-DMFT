From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0014_step04_gaussian_bilinear_expansion :
  forall (K g J G11 G12 G13 G14 G22 G23 G24 G33 G34 G44 J1 J2 J3 J4 : R),
  0 < K ->
  ((- (g ^ 2 / (2 * K)) - J * g =
    - ((g + K * J) ^ 2 / (2 * K)) + (1 / 2) * K * J ^ 2) /\
   (exp (- (g ^ 2 / (2 * K)) - J * g) =
    exp (- ((g + K * J) ^ 2 / (2 * K))) * exp ((1 / 2) * K * J ^ 2)) /\
   (- (1 / 2) *
      (J1 * (G11 * J1 + G12 * J2 + G13 * J3 + G14 * J4) +
       J2 * (G12 * J1 + G22 * J2 + G23 * J3 + G24 * J4) +
       J3 * (G13 * J1 + G23 * J2 + G33 * J3 + G34 * J4) +
       J4 * (G14 * J1 + G24 * J2 + G34 * J3 + G44 * J4)) =
    - (1 / 2) * J1 ^ 2 * G11 - J1 * J2 * G12 - J1 * J3 * G13 -
    J1 * J4 * G14 - (1 / 2) * J2 ^ 2 * G22 - J2 * J3 * G23 -
    J2 * J4 * G24 - (1 / 2) * J3 ^ 2 * G33 - J3 * J4 * G34 -
    (1 / 2) * J4 ^ 2 * G44)).
Proof.
  intros K g J G11 G12 G13 G14 G22 G23 G24 G33 G34 G44 J1 J2 J3 J4 HK.
  repeat split.
  - field; lra.
  - replace (- (g ^ 2 / (2 * K)) - J * g)
      with (- ((g + K * J) ^ 2 / (2 * K)) + (1 / 2) * K * J ^ 2)
      by (field; lra).
    rewrite exp_plus.
    reflexivity.
  - field; lra.
Qed.
