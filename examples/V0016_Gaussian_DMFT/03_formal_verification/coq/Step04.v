From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0016_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (J : Vec) (K : Mat),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * sumN 4 (fun a => J a * dot 4 (fun b => K a b) J)
       = - (1 / 2) * sumN 4 (fun a => sumN 4 (fun b => K a b * J a * J b))).
Proof.
  intros D K_dim L_mat q J K.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - assert (H : sumN 4 (fun a => J a * dot 4 (fun b => K a b) J)
               = sumN 4 (fun a => sumN 4 (fun b => K a b * J a * J b))).
    { unfold dot.
      apply sumN_ext. intros a Ha.
      rewrite <- (sumN_scale_l 4 (J a) (fun b => K a b * J b)).
      apply sumN_ext. intros b Hb.
      ring. }
    rewrite H.
    reflexivity.
Qed.
