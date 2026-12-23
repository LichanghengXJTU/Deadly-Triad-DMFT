From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0197_ngq_step05_trace_Q_parameters :
  forall (B : nat) (feta Ftr Feta : nat -> R) (Xw Xpi Xeta : R),
    sumN B (fun b : nat =>
      (feta b * Xw + Ftr b * Xpi + Feta b * Xeta) ^ 2)
    =
      Xw ^ 2 * sumN B (fun b : nat => feta b ^ 2)
      + 2 * Xw * Xpi * sumN B (fun b : nat => feta b * Ftr b)
      + Xpi ^ 2 * sumN B (fun b : nat => Ftr b ^ 2)
      + Xeta ^ 2 * sumN B (fun b : nat => Feta b ^ 2)
      + 2 * Xw * Xeta * sumN B (fun b : nat => feta b * Feta b)
      + 2 * Xpi * Xeta * sumN B (fun b : nat => Ftr b * Feta b).
Proof.
  intros B feta Ftr Feta Xw Xpi Xeta.
  assert (Hdecomp :
    sumN B (fun b : nat =>
      (feta b * Xw + Ftr b * Xpi + Feta b * Xeta) ^ 2)
    =
    sumN B (fun b : nat =>
      Xw ^ 2 * (feta b ^ 2)
      + (2 * Xw * Xpi) * (feta b * Ftr b)
      + Xpi ^ 2 * (Ftr b ^ 2)
      + Xeta ^ 2 * (Feta b ^ 2)
      + (2 * Xw * Xeta) * (feta b * Feta b)
      + (2 * Xpi * Xeta) * (Ftr b * Feta b))).
  { apply sumN_ext. intros b Hb. ring. }
  rewrite Hdecomp.
  repeat rewrite sumN_plus.
  repeat rewrite sumN_scale_l.
  ring.
Qed.
