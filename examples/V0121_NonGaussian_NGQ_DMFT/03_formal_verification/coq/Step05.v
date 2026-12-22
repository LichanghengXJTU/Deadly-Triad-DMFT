From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0121_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka : nat -> R) (vw vp : nat -> Vec) (j l : nat),
    sumN B (fun b => (kc b * vw b j) * (kc b * vw b l))
      = sumN B (fun b => kc b ^ 2 * (vw b j * vw b l))
    /\ sumN B (fun b => (kc b * vw b j) * (ka b * vp b l))
      = sumN B (fun b => kc b * ka b * (vw b j * vp b l))
    /\ sumN B (fun b => (ka b * vp b j) * (ka b * vp b l))
      = sumN B (fun b => ka b ^ 2 * (vp b j * vp b l)).
Proof.
  intros B kc ka vw vp j l.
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
