From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0127_ngq_step05_trace_Q_parameters :
  forall (B : nat) (Fw Fpi Feta : nat -> R),
    sumN B (fun b => (Fw b + Fpi b + Feta b) ^ 2) =
      sumN B (fun b => Fw b * Fw b) +
      sumN B (fun b => Fpi b * Fpi b) +
      sumN B (fun b => Feta b * Feta b) +
      2 * sumN B (fun b => Fw b * Fpi b) +
      2 * sumN B (fun b => Fw b * Feta b) +
      2 * sumN B (fun b => Fpi b * Feta b).
Proof.
  intros B Fw Fpi Feta.
  rewrite (sumN_ext B
    (fun b => (Fw b + Fpi b + Feta b) ^ 2)
    (fun b => Fw b * Fw b + Fpi b * Fpi b + Feta b * Feta b
              + 2 * (Fw b * Fpi b)
              + 2 * (Fw b * Feta b)
              + 2 * (Fpi b * Feta b))).
  2: { intros b Hb. ring. }
  repeat rewrite sumN_plus.
  repeat rewrite sumN_scale_l.
  ring.
Qed.
