From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0025_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_N : R) (Phi : Mat) (cw : nat -> R),
    sumN B (fun i =>
      sumN N (fun k => gram_from_Phi N inv_N Phi i k * cw k))
    =
    sumN N (fun k =>
      cw k * sumN B (fun i => gram_from_Phi N inv_N Phi i k)).
Proof.
  intros N B inv_N Phi cw.
  rewrite (sumN_comm B N
    (fun i k => gram_from_Phi N inv_N Phi i k * cw k)).
  apply sumN_ext.
  intros k Hk.
  rewrite sumN_scale_r.
  ring.
Qed.
