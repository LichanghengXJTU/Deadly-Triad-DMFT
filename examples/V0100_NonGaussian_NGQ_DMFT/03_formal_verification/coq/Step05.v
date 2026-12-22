From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0100_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka : nat -> R) (K : nat -> nat -> R),
    sumN B (fun b => sumN B (fun c => kc b * kc c * K b c))
      = sumN B (fun b => kc b * sumN B (fun c => kc c * K b c))
    /\
    sumN B (fun b => sumN B (fun c => ka b * ka c * K b c))
      = sumN B (fun b => ka b * sumN B (fun c => ka c * K b c))
    /\
    sumN B (fun b => sumN B (fun c => kc b * ka c * K b c))
      = sumN B (fun b => kc b * sumN B (fun c => ka c * K b c)).
Proof.
  intros B kc ka K.
  repeat match goal with |- _ /\ _ => split end.
  - transitivity (sumN B (fun b => sumN B (fun c => kc b * (kc c * K b c)))).
    + apply sumN_ext. intros b Hb. apply sumN_ext. intros c Hc. ring.
    + apply sumN_ext. intros b Hb. apply sumN_scale_l.
  - transitivity (sumN B (fun b => sumN B (fun c => ka b * (ka c * K b c)))).
    + apply sumN_ext. intros b Hb. apply sumN_ext. intros c Hc. ring.
    + apply sumN_ext. intros b Hb. apply sumN_scale_l.
  - transitivity (sumN B (fun b => sumN B (fun c => kc b * (ka c * K b c)))).
    + apply sumN_ext. intros b Hb. apply sumN_ext. intros c Hc. ring.
    + apply sumN_ext. intros b Hb. apply sumN_scale_l.
Qed.
