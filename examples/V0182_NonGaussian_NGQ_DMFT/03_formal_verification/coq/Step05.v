From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0182_ngq_step05_trace_Q_parameters :
  forall (B : nat) (K : nat -> nat -> R) (aw ap : nat -> R)
         (kc ka invB2 : R),
    sumN B (fun b => sumN B (fun c => invB2 * K b c * (kc * aw b) * (kc * aw c)))
      = kc ^ 2 * sumN B (fun b => sumN B (fun c => invB2 * K b c * aw b * aw c))
    /\
    sumN B (fun b => sumN B (fun c => invB2 * K b c * (ka * ap b) * (ka * ap c)))
      = ka ^ 2 * sumN B (fun b => sumN B (fun c => invB2 * K b c * ap b * ap c))
    /\
    sumN B (fun b => sumN B (fun c => invB2 * K b c * (kc * aw b) * (ka * ap c)))
      = kc * ka * sumN B (fun b => sumN B (fun c => invB2 * K b c * aw b * ap c)).
Proof.
  intros B K aw ap kc ka invB2.
  repeat match goal with |- _ /\ _ => split end.
  - rewrite <- (sumN_scale_l B (kc ^ 2)
       (fun b => sumN B (fun c => invB2 * K b c * aw b * aw c))).
    apply sumN_ext; intros b Hb.
    rewrite <- (sumN_scale_l B (kc ^ 2)
       (fun c => invB2 * K b c * aw b * aw c)).
    apply sumN_ext; intros c Hc.
    ring.
  - rewrite <- (sumN_scale_l B (ka ^ 2)
       (fun b => sumN B (fun c => invB2 * K b c * ap b * ap c))).
    apply sumN_ext; intros b Hb.
    rewrite <- (sumN_scale_l B (ka ^ 2)
       (fun c => invB2 * K b c * ap b * ap c)).
    apply sumN_ext; intros c Hc.
    ring.
  - rewrite <- (sumN_scale_l B (kc * ka)
       (fun b => sumN B (fun c => invB2 * K b c * aw b * ap c))).
    apply sumN_ext; intros b Hb.
    rewrite <- (sumN_scale_l B (kc * ka)
       (fun c => invB2 * K b c * aw b * ap c)).
    apply sumN_ext; intros c Hc.
    ring.
Qed.
