From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0027_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (K_mat : Mat) (J_vec : Vec),
    - (1 / 2) *
        sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) * sumN 3%nat (fun a : nat => J_vec a * dot 3%nat (K_mat a) J_vec)
      = - (1 / 2) *
          (J_vec 0%nat * K_mat 0%nat 0%nat * J_vec 0%nat
           + J_vec 1%nat * K_mat 1%nat 1%nat * J_vec 1%nat
           + J_vec 2%nat * K_mat 2%nat 2%nat * J_vec 2%nat
           + J_vec 0%nat * K_mat 0%nat 1%nat * J_vec 1%nat
           + J_vec 0%nat * K_mat 0%nat 2%nat * J_vec 2%nat
           + J_vec 1%nat * K_mat 1%nat 0%nat * J_vec 0%nat
           + J_vec 1%nat * K_mat 1%nat 2%nat * J_vec 2%nat
           + J_vec 2%nat * K_mat 2%nat 0%nat * J_vec 0%nat
           + J_vec 2%nat * K_mat 2%nat 1%nat * J_vec 1%nat).
Proof.
  intros D K_dim L_mat q K_mat J_vec.
  repeat match goal with |- _ /\ _ => split end.
  - apply (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hsum :
        sumN 3%nat (fun a : nat => J_vec a * dot 3%nat (K_mat a) J_vec)
        =
        (J_vec 0%nat * K_mat 0%nat 0%nat * J_vec 0%nat
         + J_vec 1%nat * K_mat 1%nat 1%nat * J_vec 1%nat
         + J_vec 2%nat * K_mat 2%nat 2%nat * J_vec 2%nat
         + J_vec 0%nat * K_mat 0%nat 1%nat * J_vec 1%nat
         + J_vec 0%nat * K_mat 0%nat 2%nat * J_vec 2%nat
         + J_vec 1%nat * K_mat 1%nat 0%nat * J_vec 0%nat
         + J_vec 1%nat * K_mat 1%nat 2%nat * J_vec 2%nat
         + J_vec 2%nat * K_mat 2%nat 0%nat * J_vec 0%nat
         + J_vec 2%nat * K_mat 2%nat 1%nat * J_vec 1%nat)).
    { unfold dot; simpl; ring. }
    rewrite Hsum.
    reflexivity.
Qed.
