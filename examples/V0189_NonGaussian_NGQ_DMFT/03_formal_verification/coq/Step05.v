From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0189_ngq_step05_trace_Q_parameters :
  forall (B : nat) (Aww App Awp : R)
         (kc ka f1 f2 : nat -> R),
    sumN B (fun b => (kc b) ^ 2 * (f1 b) ^ 2 * Aww)
    + sumN B (fun b => (ka b) ^ 2 * (f2 b) ^ 2 * App)
    + 2 * sumN B (fun b => (kc b * ka b) * (f1 b * f2 b) * Awp)
    =
    sumN B (fun b =>
      Aww * ((kc b) ^ 2 * (f1 b) ^ 2)
      + App * ((ka b) ^ 2 * (f2 b) ^ 2)
      + 2 * Awp * ((kc b * ka b) * (f1 b * f2 b))).
Proof.
  intros B Aww App Awp kc ka f1 f2.
  rewrite <- (sumN_scale_l B 2
    (fun b => (kc b * ka b) * (f1 b * f2 b) * Awp)).
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros b Hb.
  ring.
Qed.
