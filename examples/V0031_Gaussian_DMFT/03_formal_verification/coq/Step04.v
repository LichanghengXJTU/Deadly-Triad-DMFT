From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0031_step04_gaussian_bilinear_expansion :
  forall (K J g J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R),
    K <> 0 ->
    (exp (- (g ^ 2 / (2 * K) + J * g)) =
     exp (- ((g + K * J) ^ 2) / (2 * K) + K * J ^ 2 / 2)) /\
    (((- (1 / 2)) *
        (J1 * (K11 * J1 + K12 * J2 + K13 * J3 + K14 * J4) +
         J2 * (K12 * J1 + K22 * J2 + K23 * J3 + K24 * J4) +
         J3 * (K13 * J1 + K23 * J2 + K33 * J3 + K34 * J4) +
         J4 * (K14 * J1 + K24 * J2 + K34 * J3 + K44 * J4))) =
     ((- (1 / 2)) *
        (J1 * K11 * J1 + J1 * K12 * J2 + J1 * K13 * J3 + J1 * K14 * J4 +
         J2 * K12 * J1 + J2 * K22 * J2 + J2 * K23 * J3 + J2 * K24 * J4 +
         J3 * K13 * J1 + J3 * K23 * J2 + J3 * K33 * J3 + J3 * K34 * J4 +
         J4 * K14 * J1 + J4 * K24 * J2 + J4 * K34 * J3 + J4 * K44 * J4))).
Proof.
  intros K J g J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 HK.
  split.
  - apply f_equal.
    assert (H2K : 2 * K <> 0) by (intro H2; apply HK; lra).
    field; try exact H2K; nra.
  - field; nra.
Qed.
