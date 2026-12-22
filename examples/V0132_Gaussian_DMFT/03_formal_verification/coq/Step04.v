From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_J4 (N : nat) (z : Vec) (P : Param4) : nat -> R :=
  fun i =>
    match i with
    | O => dot N (p4_w P) z
    | S O => dot N (p4_pi P) z
    | S (S O) => dot N (p4_mu P) z
    | S (S (S O)) => dot N (p4_aux P) z
    | _ => 0%R
    end.

Definition step04_K4
    (k00 k11 k22 k33 k01 k02 k03 k12 k13 k23 : R) : Mat :=
  fun i j =>
    match i with
    | O =>
        match j with
        | O => k00
        | S O => k01
        | S (S O) => k02
        | S (S (S O)) => k03
        | _ => 0%R
        end
    | S O =>
        match j with
        | O => k01
        | S O => k11
        | S (S O) => k12
        | S (S (S O)) => k13
        | _ => 0%R
        end
    | S (S O) =>
        match j with
        | O => k02
        | S O => k12
        | S (S O) => k22
        | S (S (S O)) => k23
        | _ => 0%R
        end
    | S (S (S O)) =>
        match j with
        | O => k03
        | S O => k13
        | S (S O) => k23
        | S (S (S O)) => k33
        | _ => 0%R
        end
    | _ => 0%R
    end.

Definition step04_Q_bilin (N : nat) (P : Param4) (z : Vec) (K : Mat) : R :=
  sumN (4%nat) (fun a =>
    sumN (4%nat) (fun b =>
      step04_J4 N z P a * step04_J4 N z P b * K a b)).

Definition step04_Q_explicit
    (N : nat) (P : Param4) (z : Vec)
    (k00 k11 k22 k33 k01 k02 k03 k12 k13 k23 : R) : R :=
  let j0 := step04_J4 N z P O in
  let j1 := step04_J4 N z P (S O) in
  let j2 := step04_J4 N z P (S (S O)) in
  let j3 := step04_J4 N z P (S (S (S O))) in
  k00 * j0 ^ 2 + k11 * j1 ^ 2 + k22 * j2 ^ 2 + k33 * j3 ^ 2
  + 2 * k01 * j0 * j1 + 2 * k02 * j0 * j2 + 2 * k03 * j0 * j3
  + 2 * k12 * j1 * j2 + 2 * k13 * j1 * j3 + 2 * k23 * j2 * j3.

Theorem v0132_step04_gaussian_bilinear_expansion :
  forall (N : nat) (P : Param4) (z q : Vec) (L_mat : Mat)
         (k00 k11 k22 k33 k01 k02 k03 k12 k13 k23 : R),
    ( - (1 / 2) * sumN (4%nat) (fun a => (sumN N (fun i => L_mat i a * q i)) ^ 2)
      = - (1 / 2) * quad_form N (mat_mul_gram N (4%nat) L_mat) q )
    /\
    ( - (1 / 2) *
        step04_Q_bilin N P z
          (step04_K4 k00 k11 k22 k33 k01 k02 k03 k12 k13 k23)
      = - (1 / 2) *
        step04_Q_explicit N P z
          k00 k11 k22 k33 k01 k02 k03 k12 k13 k23 ).
Proof.
  intros N P z q L_mat k00 k11 k22 k33 k01 k02 k03 k12 k13 k23.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (HQ :
        step04_Q_bilin N P z
          (step04_K4 k00 k11 k22 k33 k01 k02 k03 k12 k13 k23)
        = step04_Q_explicit N P z
          k00 k11 k22 k33 k01 k02 k03 k12 k13 k23).
    { unfold step04_Q_bilin, step04_Q_explicit, step04_J4, step04_K4.
      simpl. ring. }
    rewrite HQ. reflexivity.
Qed.
