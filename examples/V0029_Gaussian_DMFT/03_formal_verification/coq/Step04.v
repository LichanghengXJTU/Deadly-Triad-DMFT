From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0029_step04_gaussian_bilinear_expansion :
  forall (h J1 J2 J3 L1 L2 L3 q1 q2 q3
          K11 K12 K13 K21 K22 K23 K31 K32 K33 : R),
    and
      (exp (h * (J1 + J2) ^ 2)
         = exp (h * J1 ^ 2) *
           exp (2 * h * J1 * J2) *
           exp (h * J2 ^ 2))
      (and
        ((- (1 / 2)) *
           (J1 * (K11 * J1 + K12 * J2 + K13 * J3) +
            J2 * (K21 * J1 + K22 * J2 + K23 * J3) +
            J3 * (K31 * J1 + K32 * J2 + K33 * J3))
           =
         (- (1 / 2)) *
           (K11 * J1 ^ 2 + K12 * J1 * J2 + K13 * J1 * J3 +
            K21 * J2 * J1 + K22 * J2 ^ 2 + K23 * J2 * J3 +
            K31 * J3 * J1 + K32 * J3 * J2 + K33 * J3 ^ 2))
        ((- (1 / 2)) *
           (L1 * q1 + L2 * q2 + L3 * q3) ^ 2
           =
         (- (1 / 2)) *
           (L1 ^ 2 * q1 ^ 2 + L2 ^ 2 * q2 ^ 2 + L3 ^ 2 * q3 ^ 2 +
            2 * L1 * L2 * q1 * q2 + 2 * L1 * L3 * q1 * q3 +
            2 * L2 * L3 * q2 * q3))).
Proof.
  intros h J1 J2 J3 L1 L2 L3 q1 q2 q3
         K11 K12 K13 K21 K22 K23 K31 K32 K33.
  repeat split.
  - rewrite <- exp_plus.
    rewrite <- exp_plus.
    f_equal.
    ring.
  - assert (Hinner :
        J1 * (K11 * J1 + K12 * J2 + K13 * J3) +
        J2 * (K21 * J1 + K22 * J2 + K23 * J3) +
        J3 * (K31 * J1 + K32 * J2 + K33 * J3)
        =
        K11 * J1 ^ 2 + K12 * J1 * J2 + K13 * J1 * J3 +
        K21 * J2 * J1 + K22 * J2 ^ 2 + K23 * J2 * J3 +
        K31 * J3 * J1 + K32 * J3 * J2 + K33 * J3 ^ 2) by ring.
    rewrite Hinner.
    reflexivity.
  - assert (Hinner :
        (L1 * q1 + L2 * q2 + L3 * q3) ^ 2
        =
        L1 ^ 2 * q1 ^ 2 + L2 ^ 2 * q2 ^ 2 + L3 ^ 2 * q3 ^ 2 +
        2 * L1 * L2 * q1 * q2 + 2 * L1 * L3 * q1 * q3 +
        2 * L2 * L3 * q2 * q3) by ring.
    rewrite Hinner.
    reflexivity.
Qed.
