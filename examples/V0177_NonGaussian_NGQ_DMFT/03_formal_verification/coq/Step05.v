From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0177_ngq_step05_trace_Q_parameters :
  forall (B : nat) (cww cpp cwp : R)
         (kc ka gw gp : nat -> R)
         (ker : nat -> nat -> R),
    sumN B (fun b =>
      sumN B (fun c =>
        cww * ((kc b * gw b) * (kc c * gw c)) * ker b c))
    = sumN B (fun b =>
      sumN B (fun c =>
        cww * (kc b * kc c) * (gw b * gw c) * ker b c))
 /\
    sumN B (fun b =>
      sumN B (fun c =>
        cpp * ((ka b * gp b) * (ka c * gp c)) * ker b c))
    = sumN B (fun b =>
      sumN B (fun c =>
        cpp * ((ka b * ka c) * (gp b * gp c)) * ker b c))
 /\
    sumN B (fun b =>
      sumN B (fun c =>
        cwp * ((kc b * gw b) * (ka c * gp c)) * ker b c))
    = sumN B (fun b =>
      sumN B (fun c =>
        cwp * ((kc b * ka c) * (gw b * gp c)) * ker b c)).
Proof.
  intros B cww cpp cwp kc ka gw gp ker.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
Qed.
