From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0255_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka Ww Wp : nat -> R),
    sumN B
      (fun b : nat =>
         (kc b * Ww b + ka b * Wp b) * (kc b * Ww b + ka b * Wp b))
    =
    sumN B
      (fun b : nat =>
         (kc b * kc b) * (Ww b * Ww b)
         + (ka b * ka b) * (Wp b * Wp b)
         + (kc b * ka b) * (Ww b * Wp b)
         + (ka b * kc b) * (Wp b * Ww b)).
Proof.
  intros B kc ka Ww Wp.
  apply sumN_ext.
  intros b Hb.
  ring.
Qed.
