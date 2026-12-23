From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0238_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka Wbase Pbase : nat -> R),
    sumN B (fun b => (kc b * Wbase b) * (kc b * Wbase b))
      = sumN B (fun b => (kc b ^ 2) * (Wbase b ^ 2)) /\
    sumN B (fun b => (ka b * Pbase b) * (ka b * Pbase b))
      = sumN B (fun b => (ka b ^ 2) * (Pbase b ^ 2)) /\
    sumN B (fun b => (kc b * Wbase b) * (ka b * Pbase b))
      = sumN B (fun b => (kc b * ka b) * (Wbase b * Pbase b)).
Proof.
  intros B kc ka Wbase Pbase.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
Qed.
