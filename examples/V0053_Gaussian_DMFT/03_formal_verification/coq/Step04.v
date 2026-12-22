From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0053_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (K : Mat) (J : Vec),
    (forall i j, (i < D)%nat -> (j < D)%nat -> K i j = K j i) ->
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * sumN D (fun i => J i * sumN D (fun j => K i j * J j))
      = - (1 / 2) * sumN D (fun i => sumN D (fun j => K i j * J i * J j)) ).
Proof.
  intros D K_dim L_mat q K J HK.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - assert (Hinner : forall i, (i < D)%nat ->
        J i * sumN D (fun j => K i j * J j)
        = sumN D (fun j => K i j * J i * J j)).
    { intros i Hi.
      rewrite <- (sumN_scale_l D (J i) (fun j => K i j * J j)).
      apply sumN_ext.
      intros j Hj.
      ring. }
    assert (Houter :
        sumN D (fun i => J i * sumN D (fun j => K i j * J j))
        = sumN D (fun i => sumN D (fun j => K i j * J i * J j))).
    { apply sumN_ext.
      intros i Hi.
      apply Hinner.
      exact Hi. }
    rewrite Houter.
    reflexivity.
Qed.
