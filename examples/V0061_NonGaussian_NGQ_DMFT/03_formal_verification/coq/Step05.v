From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_Fw (F rho Del : nat -> R) (b : nat) : R :=
  F b * rho b * Del b.

Definition Step05_Fpi (rho Del Rv feta : nat -> R) (sigpi : R) (b : nat) : R :=
  feta b * rho b * Del b * Rv b / sigpi ^ 2.

Definition Step05_Q_combo
  (B : nat) (F rho Del Rv feta : nat -> R)
  (sigpi c1 c2 c3 c4 c5 c6 : R) : R :=
  (1 / INR B) *
  sumN B (fun b =>
    c1 * (Step05_Fw F rho Del b * Step05_Fw F rho Del b)
  + c2 * (Step05_Fpi rho Del Rv feta sigpi b * Step05_Fpi rho Del Rv feta sigpi b)
  + c3 * (Step05_Fw F rho Del b * Step05_Fpi rho Del Rv feta sigpi b)
  + c4 * (feta b * feta b)
  + c5 * (Step05_Fw F rho Del b * feta b)
  + c6 * (Step05_Fpi rho Del Rv feta sigpi b * feta b)).

Definition Step05_Q_combo_expanded
  (B : nat) (F rho Del Rv feta : nat -> R)
  (sigpi c1 c2 c3 c4 c5 c6 : R) : R :=
  (1 / INR B) *
  sumN B (fun b =>
    c1 * (F b ^ 2 * rho b ^ 2 * Del b ^ 2)
  + c2 * (feta b ^ 2 * rho b ^ 2 * Del b ^ 2 * Rv b ^ 2 / sigpi ^ 4)
  + c3 * (F b * feta b * rho b ^ 2 * Del b ^ 2 * Rv b / sigpi ^ 2)
  + c4 * feta b ^ 2
  + c5 * (F b * rho b * Del b * feta b)
  + c6 * (feta b ^ 2 * rho b * Del b * Rv b / sigpi ^ 2)).

Theorem v0061_ngq_step05_trace_Q_parameters :
  forall (B : nat) (F rho Del Rv feta : nat -> R)
         (sigpi c1 c2 c3 c4 c5 c6 : R),
    sigpi <> 0 ->
    Step05_Q_combo B F rho Del Rv feta sigpi c1 c2 c3 c4 c5 c6 =
    Step05_Q_combo_expanded B F rho Del Rv feta sigpi c1 c2 c3 c4 c5 c6.
Proof.
  intros B F rho Del Rv feta sigpi c1 c2 c3 c4 c5 c6 Hsig.
  unfold Step05_Q_combo, Step05_Q_combo_expanded.
  apply Rmult_eq_compat_l.
  apply sumN_ext.
  intros b Hb.
  assert (Hsig2 : sigpi ^ 2 <> 0) by (intro H; apply Hsig; nra).
  assert (Hsig4 : sigpi ^ 4 <> 0) by (intro H; apply Hsig2; nra).
  unfold Step05_Fw, Step05_Fpi.
  field; try assumption; try lra; try nra.
Qed.
