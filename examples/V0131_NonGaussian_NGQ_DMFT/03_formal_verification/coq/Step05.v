From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0131_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka a b : nat -> R),
    sumN B (fun r => (kc r * a r + ka r * b r) ^ 2) =
    sumN B (fun r =>
      (kc r) ^ 2 * (a r) ^ 2 +
      (ka r) ^ 2 * (b r) ^ 2 +
      2 * (kc r * ka r) * (a r * b r)).
Proof.
  intros B kc ka a b.
  apply sumN_ext.
  intros i Hi.
  ring.
Qed.
