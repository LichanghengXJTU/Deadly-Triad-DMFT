From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0166_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka gw gp : nat -> R) (K : nat -> nat -> R),
    (sumN B (fun b => sumN B (fun c =>
        (kc b * gw b) * (kc c * gw c) * K b c))
     = sumN B (fun b => sumN B (fun c =>
        (kc b * kc c) * (gw b * gw c) * K b c)))
    /\
    (sumN B (fun b => sumN B (fun c =>
        (ka b * gp b) * (ka c * gp c) * K b c))
     = sumN B (fun b => sumN B (fun c =>
        (ka b * ka c) * (gp b * gp c) * K b c)))
    /\
    (sumN B (fun b => sumN B (fun c =>
        (kc b * gw b) * (ka c * gp c) * K b c))
     = sumN B (fun b => sumN B (fun c =>
        (kc b * ka c) * (gw b * gp c) * K b c)))
    /\
    (sumN B (fun b => (kc b * gw b) ^ 2 * K b b
                    + (ka b * gp b) ^ 2 * K b b
                    + (kc b * gw b) * (ka b * gp b) * K b b)
     = sumN B (fun b => (kc b) ^ 2 * (gw b) ^ 2 * K b b
                      + (ka b) ^ 2 * (gp b) ^ 2 * K b b
                      + (kc b * ka b) * (gw b * gp b) * K b b))
    /\
    ((sumN B (fun b => sumN B (fun c =>
        (kc b * gw b) * (kc c * gw c) * K b c)))
     + (sumN B (fun b => sumN B (fun c =>
        (ka b * gp b) * (ka c * gp c) * K b c)))
     + (sumN B (fun b => sumN B (fun c =>
        (kc b * gw b) * (ka c * gp c) * K b c)))
     =
     sumN B (fun b => sumN B (fun c =>
        (kc b * kc c) * (gw b * gw c) * K b c
      + (ka b * ka c) * (gp b * gp c) * K b c
      + (kc b * ka c) * (gw b * gp c) * K b c))).
Proof.
  intros B kc ka gw gp K.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - apply sumN_ext; intros b Hb.
    apply sumN_ext; intros c Hc.
    ring.
  - apply sumN_ext; intros b Hb.
    ring.
  - rewrite <- sumN_plus.
    rewrite <- sumN_plus.
    apply sumN_ext; intros b Hb.
    rewrite <- sumN_plus.
    rewrite <- sumN_plus.
    apply sumN_ext; intros c Hc.
    ring.
Qed.
