From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0257_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka g : nat -> R),
    sumN B (fun b => (kc b * g b) ^ 2) =
      sumN B (fun b => (kc b) ^ 2 * (g b) ^ 2) /\
    sumN B (fun b => (ka b * g b) ^ 2) =
      sumN B (fun b => (ka b) ^ 2 * (g b) ^ 2) /\
    sumN B (fun b => (kc b * g b) * (ka b * g b)) =
      sumN B (fun b => kc b * ka b * (g b) ^ 2) /\
    sumN B (fun b => (kc b * g b) ^ 2) +
      sumN B (fun b => (ka b * g b) ^ 2) +
      sumN B (fun b => (kc b * g b) * (ka b * g b)) =
      sumN B (fun b =>
        (kc b) ^ 2 * (g b) ^ 2 +
        (ka b) ^ 2 * (g b) ^ 2 +
        kc b * ka b * (g b) ^ 2).
Proof.
  intros B kc ka g.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
  - apply sumN_ext. intros b Hb. ring.
  - rewrite <- sumN_plus.
    rewrite <- sumN_plus.
    apply sumN_ext. intros b Hb. ring.
Qed.
