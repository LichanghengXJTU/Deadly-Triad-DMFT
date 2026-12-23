From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0233_ngq_step05_trace_Q_parameters :
  forall (B : nat) (eta_w eta_pi kw kp nw np : R) (F : nat -> R),
    kw = eta_w / INR B ->
    kp = eta_pi / INR B ->
    sumN B (fun b => (kw * F b) ^ 2)
      = kw ^ 2 * sumN B (fun b => (F b) ^ 2) /\
    sumN B (fun b => (kp * F b) ^ 2)
      = kp ^ 2 * sumN B (fun b => (F b) ^ 2) /\
    sumN B (fun b => (kw * F b) * (kp * F b))
      = kw * kp * sumN B (fun b => (F b) ^ 2) /\
    (sumN B (fun b => (kw * F b) ^ 2) * nw ^ 2
     + sumN B (fun b => (kp * F b) ^ 2) * np ^ 2
     + 2 * sumN B (fun b => (kw * F b) * (kp * F b)) * nw * np)
      = sumN B (fun b => ((kw * F b) * nw + (kp * F b) * np) ^ 2).
Proof.
  intros B eta_w eta_pi kw kp nw np F Hkw Hkp.
  repeat match goal with |- _ /\ _ => split end.
  - rewrite <- sumN_scale_l.
    apply sumN_ext; intros b Hb; ring.
  - rewrite <- sumN_scale_l.
    apply sumN_ext; intros b Hb; ring.
  - rewrite <- sumN_scale_l.
    apply sumN_ext; intros b Hb; ring.
  - rewrite <- (sumN_scale_r B (nw ^ 2) (fun b => (kw * F b) ^ 2)).
    rewrite <- (sumN_scale_r B (np ^ 2) (fun b => (kp * F b) ^ 2)).
    replace (2 * sumN B (fun b => (kw * F b) * (kp * F b)) * nw * np)
      with (sumN B (fun b => (kw * F b) * (kp * F b)) * (2 * nw * np)) by ring.
    rewrite <- (sumN_scale_r B (2 * nw * np) (fun b => (kw * F b) * (kp * F b))).
    rewrite <- sumN_plus.
    rewrite <- sumN_plus.
    apply sumN_ext; intros b Hb; ring.
Qed.
