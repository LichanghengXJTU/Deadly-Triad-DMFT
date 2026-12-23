From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0243_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kw kpi gw gpi : nat -> R),
    (0 < B)%nat ->
    (1 / INR B) * sumN B (fun b => (kw b * gw b) ^ 2)
      = (1 / INR B) * sumN B (fun b => (kw b) ^ 2 * (gw b) ^ 2) /\
    (1 / INR B) * sumN B (fun b => (kpi b * gpi b) ^ 2)
      = (1 / INR B) * sumN B (fun b => (kpi b) ^ 2 * (gpi b) ^ 2) /\
    (1 / INR B) * sumN B (fun b => (kw b * gw b) * (kpi b * gpi b))
      = (1 / INR B) * sumN B (fun b => (kw b * kpi b) * (gw b * gpi b)).
Proof.
  intros B kw kpi gw gpi _HB.
  repeat match goal with |- _ /\ _ => split end.
  - f_equal.
    apply sumN_ext.
    intros b _Hb.
    ring.
  - f_equal.
    apply sumN_ext.
    intros b _Hb.
    ring.
  - f_equal.
    apply sumN_ext.
    intros b _Hb.
    ring.
Qed.
