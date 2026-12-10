From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
Open Scope R_scope.

Theorem v0021_step04_gaussian_bilinear_expansion :
  (forall c K J : R,
     exp (- (c * K * J ^ 2)) * exp (c * K * J ^ 2) = 1) /\
  (forall (N : nat) (J : nat -> R) (Kmat : nat -> nat -> R),
     - (1 / 2) * sumN N (fun a => J a * sumN N (fun b => Kmat a b * J b)) =
     - (1 / 2) * sumN N (fun a => sumN N (fun b => J a * Kmat a b * J b))) /\
  (forall J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R,
     - (1 / 2) *
       (J1 * (K11 * J1 + K12 * J2 + K13 * J3 + K14 * J4) +
        J2 * (K12 * J1 + K22 * J2 + K23 * J3 + K24 * J4) +
        J3 * (K13 * J1 + K23 * J2 + K33 * J3 + K34 * J4) +
        J4 * (K14 * J1 + K24 * J2 + K34 * J3 + K44 * J4)) =
     - (1 / 2) *
       (K11 * J1 ^ 2 + 2 * K12 * J1 * J2 + 2 * K13 * J1 * J3 +
        2 * K14 * J1 * J4 + K22 * J2 ^ 2 + 2 * K23 * J2 * J3 +
        2 * K24 * J2 * J4 + K33 * J3 ^ 2 + 2 * K34 * J3 * J4 +
        K44 * J4 ^ 2)).
Proof.
  split.
  - intros c K J.
    rewrite <- exp_plus.
    replace ((- (c * K * J ^ 2)) + (c * K * J ^ 2)) with 0 by ring.
    apply exp_0.
  - split.
    + intros N J Kmat.
      replace (sumN N (fun a => J a * sumN N (fun b => Kmat a b * J b)))
        with (sumN N (fun a => sumN N (fun b => J a * Kmat a b * J b)))
        by (apply sumN_ext; intros a Ha;
            rewrite <- (sumN_scale_l N (J a) (fun b => Kmat a b * J b));
            apply sumN_ext; intros b Hb; ring).
      reflexivity.
    + intros J1 J2 J3 J4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44.
      replace
        (J1 * (K11 * J1 + K12 * J2 + K13 * J3 + K14 * J4) +
         J2 * (K12 * J1 + K22 * J2 + K23 * J3 + K24 * J4) +
         J3 * (K13 * J1 + K23 * J2 + K33 * J3 + K34 * J4) +
         J4 * (K14 * J1 + K24 * J2 + K34 * J3 + K44 * J4))
        with
        (K11 * J1 ^ 2 + 2 * K12 * J1 * J2 + 2 * K13 * J1 * J3 +
         2 * K14 * J1 * J4 + K22 * J2 ^ 2 + 2 * K23 * J2 * J3 +
         2 * K24 * J2 * J4 + K33 * J3 ^ 2 + 2 * K34 * J3 * J4 +
         K44 * J4 ^ 2) by ring.
      reflexivity.
Qed.
