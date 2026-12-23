From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0157_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka ac ap : nat -> R) (K : nat -> nat -> R),
    sumN B (fun b => sumN B (fun c =>
      (kc b * ac b) * (kc c * ac c) * K b c))
    + sumN B (fun b => sumN B (fun c =>
      (ka b * ap b) * (ka c * ap c) * K b c))
    + sumN B (fun b => sumN B (fun c =>
      (kc b * ac b) * (ka c * ap c) * K b c))
    =
    sumN B (fun b => sumN B (fun c =>
      (kc b * kc c * ac b * ac c
       + ka b * ka c * ap b * ap c
       + kc b * ka c * ac b * ap c) * K b c)).
Proof.
  intros B kc ka ac ap K.
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros b Hb.
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros c Hc.
  ring.
Qed.
