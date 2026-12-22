From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0097_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (K : Mat) (J : Vec),
    (forall i j, K i j = K j i) ->
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( sumN 4%nat (fun i => sumN 4%nat (fun j => K i j * J i * J j))
      = K 0%nat 0%nat * J 0%nat * J 0%nat + K 1%nat 1%nat * J 1%nat * J 1%nat
        + K 2%nat 2%nat * J 2%nat * J 2%nat + K 3%nat 3%nat * J 3%nat * J 3%nat
        + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
        + 2 * K 0%nat 3%nat * J 0%nat * J 3%nat + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat
        + 2 * K 1%nat 3%nat * J 1%nat * J 3%nat + 2 * K 2%nat 3%nat * J 2%nat * J 3%nat ).
Proof.
  intros D K_dim L_mat q K J HK.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold sumN; simpl.
    assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat) by (symmetry; apply HK).
    assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat) by (symmetry; apply HK).
    assert (H30 : K 3%nat 0%nat = K 0%nat 3%nat) by (symmetry; apply HK).
    assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat) by (symmetry; apply HK).
    assert (H31 : K 3%nat 1%nat = K 1%nat 3%nat) by (symmetry; apply HK).
    assert (H32 : K 3%nat 2%nat = K 2%nat 3%nat) by (symmetry; apply HK).
    rewrite H10, H20, H30, H21, H31, H32.
    ring.
Qed.
