From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_J3 (j1 j2 j3 : R) : Vec :=
  fun i : nat =>
    match i with
    | O => j1
    | S O => j2
    | S (S O) => j3
    | _ => 0
    end.

Definition Step04_K33
    (k11 k12 k13 k22 k23 k33 : R) : Mat :=
  fun i j : nat =>
    match i, j with
    | O, O => k11
    | O, S O => k12
    | O, S (S O) => k13
    | S O, O => k12
    | S O, S O => k22
    | S O, S (S O) => k23
    | S (S O), O => k13
    | S (S O), S O => k23
    | S (S O), S (S O) => k33
    | _, _ => 0
    end.

Theorem v0001_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat)
         (L_mat : nat -> nat -> R)
         (q : Vec)
         (J1 J2 J3 K11 K12 K13 K22 K23 K33 : R),
    (- (1 / 2) *
       sumN K_dim
         (fun k : nat =>
            (sumN D (fun i : nat => L_mat i k * q i)) ^ 2) =
     - (1 / 2) *
       quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (- (1 / 2) *
       sumN 3
         (fun a : nat =>
            sumN 3
              (fun b : nat =>
                 Step04_J3 J1 J2 J3 a *
                 Step04_K33 K11 K12 K13 K22 K23 K33 a b *
                 Step04_J3 J1 J2 J3 b)) =
     - (1 / 2) *
       (K11 * J1 ^ 2 +
        2 * K12 * J1 * J2 +
        2 * K13 * J1 * J3 +
        K22 * J2 ^ 2 +
        2 * K23 * J2 * J3 +
        K33 * J3 ^ 2)).
Proof.
  intros D K_dim L_mat q J1 J2 J3 K11 K12 K13 K22 K23 K33.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - set (h := (1 / 2)).
    unfold Step04_J3, Step04_K33.
    simpl.
    ring.
Qed.
