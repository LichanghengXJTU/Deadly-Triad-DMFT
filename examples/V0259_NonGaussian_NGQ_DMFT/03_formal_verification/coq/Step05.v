From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0259_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka : nat -> R),
    sumN B (fun b => (kc b + ka b) * (kc b + ka b))
      = sumN B (fun b => kc b * kc b)
        + 2 * sumN B (fun b => kc b * ka b)
        + sumN B (fun b => ka b * ka b)
    /\ sumN B (fun b => (kc b - ka b) * (kc b - ka b))
      = sumN B (fun b => kc b * kc b)
        - 2 * sumN B (fun b => kc b * ka b)
        + sumN B (fun b => ka b * ka b)
    /\ sumN B (fun b => kc b * ka b)
      = sumN B (fun b => ka b * kc b).
Proof.
  intros B kc ka.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - transitivity
      (sumN B (fun b => kc b * kc b + 2 * (kc b * ka b) + ka b * ka b)).
    + apply sumN_ext.
      intros b Hb.
      ring.
    + rewrite sumN_plus.
      rewrite sumN_plus.
      rewrite sumN_scale_l.
      reflexivity.
  - transitivity
      (sumN B (fun b => (kc b * kc b - 2 * (kc b * ka b)) + ka b * ka b)).
    + apply sumN_ext.
      intros b Hb.
      ring.
    + rewrite sumN_plus.
      rewrite sumN_minus.
      rewrite sumN_scale_l.
      reflexivity.
  - apply sumN_ext.
    intros b Hb.
    ring.
Qed.
