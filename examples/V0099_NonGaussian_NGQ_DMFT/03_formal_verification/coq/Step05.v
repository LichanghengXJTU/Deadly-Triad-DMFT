From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0099_ngq_step05_trace_Q_parameters :
  forall (B : nat) (K : nat -> nat -> R)
         (kc ka gw gp : nat -> R),
    sumN B (fun b => (kc b * gw b) *
      sumN B (fun c => (kc c * gw c) * K b c))
    = sumN B (fun b => sumN B (fun c =>
        kc b * kc c * (gw b * gw c * K b c)))
 /\ sumN B (fun b => (ka b * gp b) *
      sumN B (fun c => (ka c * gp c) * K b c))
    = sumN B (fun b => sumN B (fun c =>
        ka b * ka c * (gp b * gp c * K b c)))
 /\ sumN B (fun b => (kc b * gw b) *
      sumN B (fun c => (ka c * gp c) * K b c))
    = sumN B (fun b => sumN B (fun c =>
        kc b * ka c * (gw b * gp c * K b c))).
Proof.
  intros B K kc ka gw gp.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - apply sumN_ext. intros b Hb.
    rewrite <- sumN_scale_l.
    apply sumN_ext. intros c Hc.
    ring.
  - apply sumN_ext. intros b Hb.
    rewrite <- sumN_scale_l.
    apply sumN_ext. intros c Hc.
    ring.
  - apply sumN_ext. intros b Hb.
    rewrite <- sumN_scale_l.
    apply sumN_ext. intros c Hc.
    ring.
Qed.
