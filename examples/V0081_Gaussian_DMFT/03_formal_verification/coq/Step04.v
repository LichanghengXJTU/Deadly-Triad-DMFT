From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_J4 (j1 j2 j3 j4 : R) : Vec :=
  fun i : nat =>
    match i with
    | O => j1
    | S O => j2
    | S (S O) => j3
    | S (S (S O)) => j4
    | _ => 0
    end.

Definition step04_K4
  (k11 k12 k13 k14 k22 k23 k24 k33 k34 k44 : R) : Mat :=
  fun i j : nat =>
    match i, j with
    | O, O => k11
    | O, S O => k12
    | O, S (S O) => k13
    | O, S (S (S O)) => k14
    | S O, O => k12
    | S O, S O => k22
    | S O, S (S O) => k23
    | S O, S (S (S O)) => k24
    | S (S O), O => k13
    | S (S O), S O => k23
    | S (S O), S (S O) => k33
    | S (S O), S (S (S O)) => k34
    | S (S (S O)), O => k14
    | S (S (S O)), S O => k24
    | S (S (S O)), S (S O) => k34
    | S (S (S O)), S (S (S O)) => k44
    | _, _ => 0
    end.

Theorem v0081_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (j1 j2 j3 j4 k11 k12 k13 k14 k22 k23 k24 k33 k34 k44 : R),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN 4%nat (fun a =>
       sumN 4%nat (fun b =>
         step04_K4 k11 k12 k13 k14 k22 k23 k24 k33 k34 k44 a b
           * step04_J4 j1 j2 j3 j4 a
           * step04_J4 j1 j2 j3 j4 b))
       = k11 * j1 ^ 2 + k22 * j2 ^ 2 + k33 * j3 ^ 2 + k44 * j4 ^ 2
         + 2 * k12 * j1 * j2
         + 2 * k13 * j1 * j3
         + 2 * k14 * j1 * j4
         + 2 * k23 * j2 * j3
         + 2 * k24 * j2 * j4
         + 2 * k34 * j3 * j4).
Proof.
  intros D K_dim L_mat q j1 j2 j3 j4 k11 k12 k13 k14 k22 k23 k24 k33 k34 k44.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold step04_K4, step04_J4. cbn. ring.
Qed.
