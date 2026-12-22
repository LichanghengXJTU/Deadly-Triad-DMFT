From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_vec3 (x y z : R) : Vec :=
  fun i : nat =>
    match i with
    | 0%nat => x
    | 1%nat => y
    | 2%nat => z
    | _ => 0
    end.

Definition Step04_Kmat3 (a b c d e f : R) : Mat :=
  fun i j : nat =>
    match i, j with
    | 0%nat, 0%nat => a
    | 0%nat, 1%nat => b
    | 0%nat, 2%nat => c
    | 1%nat, 0%nat => b
    | 1%nat, 1%nat => d
    | 1%nat, 2%nat => e
    | 2%nat, 0%nat => c
    | 2%nat, 1%nat => e
    | 2%nat, 2%nat => f
    | _, _ => 0
    end.

Theorem v0095_step04_gaussian_bilinear_expansion :
  forall D K_dim L_mat q,
    - (1 / 2) *
        sumN K_dim (fun k =>
          (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    forall K11 K12 K13 K22 K23 K33 J1 J2 J3 : R,
      - (1 / 2) *
          sumN 3 (fun i =>
            sumN 3 (fun j =>
              Step04_vec3 J1 J2 J3 i *
              Step04_Kmat3 K11 K12 K13 K22 K23 K33 i j *
              Step04_vec3 J1 J2 J3 j))
        = - (1 / 2) * K11 * J1 ^ 2
          - K12 * J1 * J2
          - K13 * J1 * J3
          - (1 / 2) * K22 * J2 ^ 2
          - K23 * J2 * J3
          - (1 / 2) * K33 * J3 ^ 2.
Proof.
  intros D K_dim L_mat q.
  split.
  - apply eq08_gaussian_factor_quadratic_identity.
  - intros K11 K12 K13 K22 K23 K33 J1 J2 J3.
    unfold Step04_vec3, Step04_Kmat3.
    cbn [sumN].
    field; repeat split; try lra; try nra.
Qed.
