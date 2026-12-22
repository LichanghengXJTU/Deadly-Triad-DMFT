From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_kc (F rho Delta : nat -> R) (b : nat) : R :=
  F b * rho b * Delta b.

Definition step05_ka (F rho Delta Ract : nat -> R) (sigpi2 : R) (b : nat) : R :=
  step05_kc F rho Delta b * Ract b / sigpi2.

Theorem v0060_ngq_step05_trace_Q_parameters :
  forall (B : nat) (F rho Delta Ract : nat -> R) (sigpi2 aa bb : R),
    aa ^ 2 * sumN B (fun b => (step05_kc F rho Delta b) ^ 2)
    + 2 * aa * bb *
      sumN B (fun b => step05_kc F rho Delta b * step05_ka F rho Delta Ract sigpi2 b)
    + bb ^ 2 * sumN B (fun b => (step05_ka F rho Delta Ract sigpi2 b) ^ 2)
    =
    sumN B
      (fun b =>
         (aa * step05_kc F rho Delta b
          + bb * step05_ka F rho Delta Ract sigpi2 b) ^ 2).
Proof.
  intros B F rho Delta Ract sigpi2 aa bb.
  set (kc := step05_kc F rho Delta).
  set (ka := step05_ka F rho Delta Ract sigpi2).
  assert (Hrhs :
    sumN B (fun b => (aa * kc b + bb * ka b) ^ 2)
    = sumN B
        (fun b =>
           aa ^ 2 * kc b ^ 2
           + 2 * aa * bb * (kc b * ka b)
           + bb ^ 2 * ka b ^ 2)).
  { apply sumN_ext. intros b Hb. ring. }
  rewrite Hrhs.
  rewrite <- (sumN_scale_l B (aa ^ 2) (fun b => kc b ^ 2)).
  rewrite <- (sumN_scale_l B (2 * aa * bb) (fun b => kc b * ka b)).
  rewrite <- (sumN_scale_l B (bb ^ 2) (fun b => ka b ^ 2)).
  repeat rewrite <- sumN_plus.
  apply sumN_ext. intros b Hb. ring.
Qed.
