From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0230_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka cw cp : nat -> R),
    sumN B (fun b => (kc b * cw b) * (kc b * cw b))
      = sumN B (fun b => (kc b ^ 2) * (cw b ^ 2)) /\
    sumN B (fun b => (ka b * cp b) * (ka b * cp b))
      = sumN B (fun b => (ka b ^ 2) * (cp b ^ 2)) /\
    sumN B (fun b => (kc b * cw b) * (ka b * cp b))
      = sumN B (fun b => (kc b * ka b) * (cw b * cp b)).
Proof.
  intros B kc ka cw cp.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
Qed.
