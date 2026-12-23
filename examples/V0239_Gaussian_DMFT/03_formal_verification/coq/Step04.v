From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0239_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (Kmat : Mat) (J : Vec),
    (- (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * sumN K_dim (fun j : nat => J j * sumN K_dim (fun k : nat => Kmat j k * J k))
      = - (1 / 2) * sumN K_dim (fun j : nat => sumN K_dim (fun k : nat => Kmat j k * J j * J k))).
Proof.
  intros D K_dim L_mat q Kmat J.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hmain :
      sumN K_dim (fun j : nat => J j * sumN K_dim (fun k : nat => Kmat j k * J k))
      = sumN K_dim (fun j : nat => sumN K_dim (fun k : nat => Kmat j k * J j * J k))).
    { apply sumN_ext.
      intros j Hj.
      rewrite <- (sumN_scale_l K_dim (J j) (fun k : nat => Kmat j k * J k)).
      apply sumN_ext.
      intros k Hk.
      ring. }
    rewrite Hmain.
    reflexivity.
Qed.
