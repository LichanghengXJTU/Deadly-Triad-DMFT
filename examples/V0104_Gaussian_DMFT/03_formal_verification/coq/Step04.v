From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0104_step04_gaussian_bilinear_expansion :
  forall N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat J K,
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)
    /\
    (- (1 / 2) * sumN 4 (fun i => J i * sumN 4 (fun j => K i j * J j)) =
     - (1 / 2) * sumN 4 (fun i => sumN 4 (fun j => K i j * J i * J j))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat J K Hpp Hss.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq10_post_feature_average_36_term_expansion; assumption.
  - assert (Hinner :
      sumN 4 (fun i => J i * sumN 4 (fun j => K i j * J j)) =
      sumN 4 (fun i => sumN 4 (fun j => K i j * J i * J j))).
    { apply sumN_ext. intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros j Hj.
      ring. }
    rewrite Hinner.
    reflexivity.
Qed.
