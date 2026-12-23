From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Theorem v0192_ngq_step05_trace_Q_parameters :
  forall (B : nat) (F cw cpi : nat -> R),
    (sumN B (fun b => (F b * cw b) ^ 2) =
       sumN B (fun b => (F b) ^ 2 * (cw b) ^ 2)) /\
    (sumN B (fun b => (F b * cpi b) ^ 2) =
       sumN B (fun b => (F b) ^ 2 * (cpi b) ^ 2)) /\
    (sumN B (fun b => (F b * cw b) * (F b * cpi b)) =
       sumN B (fun b => (F b * F b) * (cw b * cpi b))).
Proof.
  intros B F cw cpi.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply sumN_ext.
    intros b Hb.
    ring.
  - apply sumN_ext.
    intros b Hb.
    ring.
  - apply sumN_ext.
    intros b Hb.
    ring.
Qed.
