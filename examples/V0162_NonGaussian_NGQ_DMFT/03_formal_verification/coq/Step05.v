From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0162_ngq_step05_trace_Q_parameters :
  forall (B : nat) (K : nat -> R) (kc ka : nat -> R),
    sumN B (fun b => K b * (kc b) ^ 2)
    + 2 * sumN B (fun b => K b * (kc b * ka b))
    + sumN B (fun b => K b * (ka b) ^ 2)
    = sumN B (fun b => K b * (kc b + ka b) ^ 2).
Proof.
  intros B K kc ka.
  rewrite <- (sumN_scale_l B 2 (fun b => K b * (kc b * ka b))).
  rewrite <- (sumN_plus B
                 (fun b => K b * (kc b) ^ 2)
                 (fun b => 2 * (K b * (kc b * ka b)))).
  rewrite <- (sumN_plus B
                 (fun b => K b * (kc b) ^ 2 + 2 * (K b * (kc b * ka b)))
                 (fun b => K b * (ka b) ^ 2)).
  apply sumN_ext.
  intros b Hb.
  simpl.
  ring.
Qed.
