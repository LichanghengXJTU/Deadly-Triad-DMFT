From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0248_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_N : R) (Phi : Mat) (c_w : Vec),
    sumN S_cnt
      (fun s =>
         inv_N * sumN N
           (fun j => Phi s j * sumN S_cnt (fun s' => Phi s' j * c_w s')))
    =
    sumN S_cnt
      (fun s =>
         sumN S_cnt
           (fun s' => gram_from_Phi N inv_N Phi s s' * c_w s')).
Proof.
  intros N S_cnt inv_N Phi c_w.
  apply sumN_ext.
  intros s Hs.
  assert (Hrhs :
    sumN S_cnt (fun s' => gram_from_Phi N inv_N Phi s s' * c_w s')
    =
    inv_N * sumN S_cnt
      (fun s' => sumN N (fun j => Phi s j * Phi s' j) * c_w s')).
  {
    unfold gram_from_Phi.
    rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros s' Hs'.
    ring.
  }
  assert (Hinner :
    sumN S_cnt
      (fun s' => sumN N (fun j => Phi s j * Phi s' j) * c_w s')
    =
    sumN N
      (fun j => Phi s j * sumN S_cnt (fun s' => Phi s' j * c_w s'))).
  {
    transitivity
      (sumN S_cnt
        (fun s' => sumN N (fun j => (Phi s j * Phi s' j) * c_w s'))).
    - apply sumN_ext.
      intros s' Hs'.
      rewrite <- sumN_scale_r.
      reflexivity.
    - rewrite sumN_comm.
      apply sumN_ext.
      intros j Hj.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros s' Hs'.
      ring.
  }
  rewrite Hrhs.
  rewrite Hinner.
  reflexivity.
Qed.
