From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0028_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (K3 : Mat) (J3 : Vec),
    (forall i j : nat, K3 i j = K3 j i) ->
    and
      ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
        = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
      ( - (1 / 2) * sumN 3%nat (fun i => J3 i * sumN 3%nat (fun k => K3 i k * J3 k))
        = - (1 / 2) *
            (K3 0%nat 0%nat * J3 0%nat * J3 0%nat
             + K3 1%nat 1%nat * J3 1%nat * J3 1%nat
             + K3 2%nat 2%nat * J3 2%nat * J3 2%nat
             + 2 * K3 0%nat 1%nat * J3 0%nat * J3 1%nat
             + 2 * K3 0%nat 2%nat * J3 0%nat * J3 2%nat
             + 2 * K3 1%nat 2%nat * J3 1%nat * J3 2%nat) ).
Proof.
  intros D K_dim L_mat q K3 J3 HK.
  repeat match goal with |- and _ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hinner :
      sumN 3%nat (fun i : nat => J3 i * sumN 3%nat (fun k : nat => K3 i k * J3 k))
      = K3 0%nat 0%nat * J3 0%nat * J3 0%nat
        + K3 1%nat 1%nat * J3 1%nat * J3 1%nat
        + K3 2%nat 2%nat * J3 2%nat * J3 2%nat
        + 2 * K3 0%nat 1%nat * J3 0%nat * J3 1%nat
        + 2 * K3 0%nat 2%nat * J3 0%nat * J3 2%nat
        + 2 * K3 1%nat 2%nat * J3 1%nat * J3 2%nat).
    { simpl.
      rewrite (HK 1%nat 0%nat), (HK 2%nat 0%nat), (HK 2%nat 1%nat).
      ring. }
    rewrite Hinner.
    reflexivity.
Qed.
