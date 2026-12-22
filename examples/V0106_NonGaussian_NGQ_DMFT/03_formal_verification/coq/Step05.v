From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0106_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka jw ja : nat -> R),
    sumN B (fun b =>
      (kc b * jw b) * (kc b * jw b) +
      (ka b * ja b) * (ka b * ja b) +
      (kc b * ka b) * (jw b * ja b))
    =
    sumN B (fun b => (kc b) ^ 2 * (jw b) ^ 2) +
    sumN B (fun b => (ka b) ^ 2 * (ja b) ^ 2) +
    sumN B (fun b => (kc b * ka b) * (jw b * ja b)).
Proof.
  intros B kc ka jw ja.
  assert (Hsplit :
    sumN B (fun b =>
      (kc b * jw b) * (kc b * jw b) +
      (ka b * ja b) * (ka b * ja b) +
      (kc b * ka b) * (jw b * ja b))
    =
    sumN B (fun b =>
      (kc b) ^ 2 * (jw b) ^ 2 +
      (ka b) ^ 2 * (ja b) ^ 2 +
      (kc b * ka b) * (jw b * ja b))).
  { apply sumN_ext.
    intros b Hb.
    ring. }
  rewrite Hsplit.
  rewrite sumN_plus.
  rewrite sumN_plus.
  reflexivity.
Qed.
