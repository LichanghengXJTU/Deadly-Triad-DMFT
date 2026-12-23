From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0172_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka kf : nat -> R)
         (Fw Fpi Feta aw api geta : nat -> R),
    sumN B (fun b => (kc b) ^ 2 * ((Fw b) ^ 2 * (aw b) ^ 2))
    + sumN B (fun b => (ka b) ^ 2 * ((Fpi b) ^ 2 * (api b) ^ 2))
    + sumN B (fun b => (kf b) ^ 2 * ((Feta b) ^ 2))
    + 2 * (
        sumN B (fun b => (kc b) * (ka b) * ((Fw b) * (Fpi b) * (aw b) * (api b)))
        + sumN B (fun b => (kc b) * (kf b) * ((Fw b) * (aw b) * (Feta b)))
        + sumN B (fun b => (ka b) * (kf b) * ((Fpi b) * (api b) * (Feta b)))
      )
    = sumN B (fun b =>
        ((kc b) * (Fw b) * (aw b)
         + (ka b) * (Fpi b) * (api b)
         + (kf b) * (Feta b)) ^ 2).
Proof.
  intros B kc ka kf Fw Fpi Feta aw api geta.
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  rewrite <- sumN_scale_l.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros b Hb.
  ring.
Qed.
