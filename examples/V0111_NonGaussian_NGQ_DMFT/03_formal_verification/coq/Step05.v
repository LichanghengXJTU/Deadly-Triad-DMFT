From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0111_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kappa_c kappa_a uw up : nat -> R),
    sumN B (fun b => (kappa_c b * uw b) ^ 2)
      = sumN B (fun b => kappa_c b ^ 2 * uw b ^ 2) /\
    sumN B (fun b => (kappa_a b * up b) ^ 2)
      = sumN B (fun b => kappa_a b ^ 2 * up b ^ 2) /\
    sumN B (fun b => (kappa_c b * uw b) * (kappa_a b * up b))
      = sumN B (fun b => kappa_c b * kappa_a b * uw b * up b).
Proof.
  intros B kappa_c kappa_a uw up.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext; intros b Hb; ring.
  - apply sumN_ext; intros b Hb; ring.
  - apply sumN_ext; intros b Hb; ring.
Qed.
