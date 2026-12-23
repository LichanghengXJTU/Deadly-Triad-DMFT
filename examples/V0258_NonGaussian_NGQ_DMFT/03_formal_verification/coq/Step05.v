From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0258_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka : nat -> R) (Bww Bwp Bpp : R),
    sumN B
      (fun b : nat =>
         kc b * kc b * Bww
         + 2 * (kc b * ka b * Bwp)
         + ka b * ka b * Bpp)
    =
    sumN B (fun b : nat => kc b * kc b * Bww)
    + 2 * sumN B (fun b : nat => kc b * ka b * Bwp)
    + sumN B (fun b : nat => ka b * ka b * Bpp).
Proof.
  intros B kc ka Bww Bwp Bpp.
  rewrite sumN_plus.
  rewrite sumN_plus.
  rewrite sumN_scale_l.
  ring.
Qed.
