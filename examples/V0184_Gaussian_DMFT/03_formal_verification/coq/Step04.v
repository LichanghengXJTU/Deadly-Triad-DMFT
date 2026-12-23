From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_quad_bilinear (N : nat) (K : nat -> nat -> R) (J : Vec) : R :=
  sumN N (fun i => sumN N (fun j => K i j * J i * J j)).

Definition step04_KJ (N : nat) (K : nat -> nat -> R) (J : Vec) (i : nat) : R :=
  sumN N (fun j => K i j * J j).

Definition step04_K3 (k11 k12 k13 k22 k23 k33 : R) : Mat :=
  fun i j =>
    match i with
    | 0%nat =>
        match j with
        | 0%nat => k11
        | 1%nat => k12
        | 2%nat => k13
        | _ => 0
        end
    | 1%nat =>
        match j with
        | 0%nat => k12
        | 1%nat => k22
        | 2%nat => k23
        | _ => 0
        end
    | 2%nat =>
        match j with
        | 0%nat => k13
        | 1%nat => k23
        | 2%nat => k33
        | _ => 0
        end
    | _ => 0
    end.

Definition step04_J3 (j1 j2 j3 : R) : Vec :=
  fun i =>
    match i with
    | 0%nat => j1
    | 1%nat => j2
    | 2%nat => j3
    | _ => 0
    end.

Lemma step04_three_by_three_bilinear :
  forall k11 k12 k13 k22 k23 k33 j1 j2 j3 : R,
    step04_quad_bilinear 3%nat
      (step04_K3 k11 k12 k13 k22 k23 k33)
      (step04_J3 j1 j2 j3)
    = k11 * j1 ^ 2 + k22 * j2 ^ 2 + k33 * j3 ^ 2
      + 2 * k12 * j1 * j2 + 2 * k13 * j1 * j3 + 2 * k23 * j2 * j3.
Proof.
  intros.
  unfold step04_quad_bilinear, step04_K3, step04_J3.
  cbn [sumN].
  ring.
Qed.

Theorem v0184_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : Vec)
         (N : nat) (K : nat -> nat -> R) (J : Vec)
         (k11 k12 k13 k22 k23 k33 j1 j2 j3 : R),
    - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\ step04_quad_bilinear N K J = dot N J (step04_KJ N K J)
    /\ step04_quad_bilinear 3%nat
         (step04_K3 k11 k12 k13 k22 k23 k33)
         (step04_J3 j1 j2 j3)
       = k11 * j1 ^ 2 + k22 * j2 ^ 2 + k33 * j3 ^ 2
         + 2 * k12 * j1 * j2 + 2 * k13 * j1 * j3 + 2 * k23 * j2 * j3.
Proof.
  intros D K_dim L_mat q N K J k11 k12 k13 k22 k23 k33 j1 j2 j3.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold step04_quad_bilinear, dot, step04_KJ.
    apply sumN_ext.
    intros i Hi.
    rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros j Hj.
    ring.
  - exact (step04_three_by_three_bilinear k11 k12 k13 k22 k23 k33 j1 j2 j3).
Qed.
