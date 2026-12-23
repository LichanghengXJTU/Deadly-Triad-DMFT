From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0190_ngq_step05_trace_Q_parameters :
  forall (B : nat) (lam_w lam_pi : R)
         (F k0 uw upi : nat -> R)
         (K : nat -> nat -> R),
    dot B
        (fun b => lam_w * (F b * uw b))
        (fun b => sumN B (fun c => K b c * (lam_w * (F c * uw c))))
    = sumN B (fun b => sumN B (fun c =>
        lam_w ^ 2 * (F b * F c * uw b * uw c * K b c)))
    /\
    dot B
        (fun b => lam_pi * (k0 b * upi b))
        (fun b => sumN B (fun c => K b c * (lam_pi * (k0 c * upi c))))
    = sumN B (fun b => sumN B (fun c =>
        lam_pi ^ 2 * (k0 b * k0 c * upi b * upi c * K b c)))
    /\
    dot B
        (fun b => lam_w * (F b * uw b))
        (fun b => sumN B (fun c => K b c * (lam_pi * (k0 c * upi c))))
    = sumN B (fun b => sumN B (fun c =>
        lam_w * lam_pi * (F b * k0 c * uw b * upi c * K b c))).
Proof.
  intros B lam_w lam_pi F k0 uw upi K.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold dot.
    apply sumN_ext; intros b Hb.
    rewrite <- (sumN_scale_l B (lam_w * (F b * uw b))
               (fun c => K b c * (lam_w * (F c * uw c)))).
    apply sumN_ext; intros c Hc.
    ring.
  - unfold dot.
    apply sumN_ext; intros b Hb.
    rewrite <- (sumN_scale_l B (lam_pi * (k0 b * upi b))
               (fun c => K b c * (lam_pi * (k0 c * upi c)))).
    apply sumN_ext; intros c Hc.
    ring.
  - unfold dot.
    apply sumN_ext; intros b Hb.
    rewrite <- (sumN_scale_l B (lam_w * (F b * uw b))
               (fun c => K b c * (lam_pi * (k0 c * upi c)))).
    apply sumN_ext; intros c Hc.
    ring.
Qed.
