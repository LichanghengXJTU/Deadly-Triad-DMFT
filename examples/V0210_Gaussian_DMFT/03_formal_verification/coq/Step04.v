From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0210_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q Jvec : Vec)
         (Kmat : nat -> nat -> R),
    (forall i j, (i < 4)%nat -> (j < 4)%nat -> Kmat i j = Kmat j i) ->
    ( - (1 / 2) * sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * sumN 4%nat
          (fun i => Jvec i * sumN 4%nat (fun j => Kmat i j * Jvec j))
      =
      (- (1 / 2) * Kmat 0%nat 0%nat * Jvec 0%nat ^ 2
       - Kmat 0%nat 1%nat * Jvec 0%nat * Jvec 1%nat
       - Kmat 0%nat 2%nat * Jvec 0%nat * Jvec 2%nat
       - Kmat 0%nat 3%nat * Jvec 0%nat * Jvec 3%nat
       - (1 / 2) * Kmat 1%nat 1%nat * Jvec 1%nat ^ 2
       - Kmat 1%nat 2%nat * Jvec 1%nat * Jvec 2%nat
       - Kmat 1%nat 3%nat * Jvec 1%nat * Jvec 3%nat
       - (1 / 2) * Kmat 2%nat 2%nat * Jvec 2%nat ^ 2
       - Kmat 2%nat 3%nat * Jvec 2%nat * Jvec 3%nat
       - (1 / 2) * Kmat 3%nat 3%nat * Jvec 3%nat ^ 2) ).
Proof.
  intros D K_dim L_mat q Jvec Kmat HK.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (H01 : Kmat 1%nat 0%nat = Kmat 0%nat 1%nat) by (apply HK; repeat constructor).
    assert (H02 : Kmat 2%nat 0%nat = Kmat 0%nat 2%nat) by (apply HK; repeat constructor).
    assert (H03 : Kmat 3%nat 0%nat = Kmat 0%nat 3%nat) by (apply HK; repeat constructor).
    assert (H12 : Kmat 2%nat 1%nat = Kmat 1%nat 2%nat) by (apply HK; repeat constructor).
    assert (H13 : Kmat 3%nat 1%nat = Kmat 1%nat 3%nat) by (apply HK; repeat constructor).
    assert (H23 : Kmat 3%nat 2%nat = Kmat 2%nat 3%nat) by (apply HK; repeat constructor).
    simpl.
    rewrite H01, H02, H03, H12, H13, H23.
    field; repeat split; try lra; try nra.
Qed.
