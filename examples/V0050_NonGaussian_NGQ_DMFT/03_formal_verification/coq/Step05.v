From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0050_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kw ka cw cp : nat -> R) (sw sp : R),
    sumN B (fun b : nat =>
      (sw * kw b * cw b) * (sw * kw b * cw b)
      + (sp * ka b * cp b) * (sp * ka b * cp b)
      + (sw * kw b * cw b) * (sp * ka b * cp b))
    =
    sumN B (fun b : nat =>
      sw * sw * ((kw b) ^ 2) * ((cw b) ^ 2)
      + sp * sp * ((ka b) ^ 2) * ((cp b) ^ 2)
      + sw * sp * (kw b * ka b) * (cw b * cp b)).
Proof.
  intros B kw ka cw cp sw sp.
  apply sumN_ext.
  intros b Hb.
  ring.
Qed.
