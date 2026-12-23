From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0152_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc : R) (ka gw gp : nat -> R) (K : nat -> nat -> R),
    (sumN B (fun b => sumN B (fun c => (kc * gw b) * (kc * gw c) * K b c))
      = kc * kc * sumN B (fun b => sumN B (fun c => gw b * gw c * K b c)))
    /\
    (sumN B (fun b => sumN B (fun c => (ka b * gp b) * (ka c * gp c) * K b c))
      = sumN B (fun b => sumN B (fun c => (ka b * ka c) * (gp b * gp c * K b c))))
    /\
    (sumN B (fun b => sumN B (fun c => (kc * gw b) * (ka c * gp c) * K b c))
      = kc * sumN B (fun b => sumN B (fun c => gw b * (ka c * gp c) * K b c))).
Proof.
  intros B kc ka gw gp K.
  repeat match goal with |- _ /\ _ => split end.
  - transitivity (sumN B (fun b => (kc * kc) * sumN B (fun c => gw b * gw c * K b c))).
    + apply sumN_ext; intros b Hb.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros c Hc.
      ring.
    + rewrite sumN_scale_l. reflexivity.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - transitivity (sumN B (fun b => kc * sumN B (fun c => gw b * (ka c * gp c) * K b c))).
    + apply sumN_ext; intros b Hb.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros c Hc.
      ring.
    + rewrite sumN_scale_l. reflexivity.
Qed.
