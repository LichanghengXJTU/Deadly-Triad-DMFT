From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0022_step04_gaussian_bilinear_expansion :
  forall (K J g K11 K12 K13 K22 K23 K33 J1 J2 J3 : R),
    K <> 0 ->
    (exp (- (g ^ 2 / (2 * K)) - J * g) =
      exp (- ((g + K * J) ^ 2 / (2 * K))) *
        exp ((1 / 2) * K * J ^ 2)) /\
    (- (1 / 2) *
        (K11 * J1 ^ 2 + 2 * K12 * J1 * J2 + 2 * K13 * J1 * J3 +
         K22 * J2 ^ 2 + 2 * K23 * J2 * J3 + K33 * J3 ^ 2) =
      - (1 / 2) * K11 * J1 ^ 2 - K12 * J1 * J2 -
        K13 * J1 * J3 - (1 / 2) * K22 * J2 ^ 2 -
        K23 * J2 * J3 - (1 / 2) * K33 * J3 ^ 2).
Proof.
  intros K J g K11 K12 K13 K22 K23 K33 J1 J2 J3 HK.
  split.
  - assert (Harg :
      - (g ^ 2 / (2 * K)) - J * g =
      - ((g + K * J) ^ 2 / (2 * K)) + (1 / 2) * K * J ^ 2).
    { field; lra. }
    rewrite Harg.
    rewrite exp_plus.
    reflexivity.
  - field; lra.
Qed.
