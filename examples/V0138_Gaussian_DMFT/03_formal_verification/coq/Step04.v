From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0138_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : Vec)
         (Jv : Vec) (Kblk : nat -> nat -> R),
    Kblk 1%nat 0%nat = Kblk 0%nat 1%nat ->
    Kblk 2%nat 0%nat = Kblk 0%nat 2%nat ->
    Kblk 2%nat 1%nat = Kblk 1%nat 2%nat ->
    ( - (1 / 2) * sumN K_dim
        (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2%nat)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * sumN 3%nat
        (fun a => sumN 3%nat (fun b => Jv a * Jv b * Kblk a b))
      = - (1 / 2) * Jv 0%nat ^ 2%nat * Kblk 0%nat 0%nat
        - Jv 0%nat * Jv 1%nat * Kblk 0%nat 1%nat
        - Jv 0%nat * Jv 2%nat * Kblk 0%nat 2%nat
        - (1 / 2) * Jv 1%nat ^ 2%nat * Kblk 1%nat 1%nat
        - Jv 1%nat * Jv 2%nat * Kblk 1%nat 2%nat
        - (1 / 2) * Jv 2%nat ^ 2%nat * Kblk 2%nat 2%nat ).
Proof.
  intros D K_dim L_mat q Jv Kblk H10 H20 H21.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - cbn [sumN].
    rewrite H10, H20, H21.
    field; repeat match goal with |- _ /\ _ => split end; lra.
Qed.
