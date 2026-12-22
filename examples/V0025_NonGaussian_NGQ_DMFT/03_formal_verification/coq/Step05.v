From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0025_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka aw ap : nat -> R),
    (sumN B (fun b => (kc b * aw b) * (kc b * aw b))
       = sumN B (fun b => kc b ^ 2 * aw b ^ 2)) /\
    (sumN B (fun b => (ka b * ap b) * (ka b * ap b))
       = sumN B (fun b => ka b ^ 2 * ap b ^ 2)) /\
    (sumN B (fun b => (kc b * aw b) * (ka b * ap b))
       = sumN B (fun b => kc b * ka b * aw b * ap b)).
Proof.
  intros B kc ka aw ap.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
Qed.
