From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_Qww (B : nat) (kc : nat -> R) (K : nat -> nat -> R) : R :=
  sumN B (fun b => sumN B (fun c => kc b * kc c * K b c)).

Definition Step05_Qcross (B : nat) (kc ka : nat -> R) (L : nat -> nat -> R) : R :=
  sumN B (fun b => sumN B (fun c => (kc b * ka c + ka b * kc c) * L b c)).

Definition Step05_Qpp (B : nat) (ka : nat -> R) (K : nat -> nat -> R) : R :=
  sumN B (fun b => sumN B (fun c => ka b * ka c * K b c)).

Definition Step05_Qtotal (B : nat) (kc ka : nat -> R)
    (K L : nat -> nat -> R) : R :=
  Step05_Qww B kc K + Step05_Qcross B kc ka L + Step05_Qpp B ka K.

Theorem v0187_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka : nat -> R) (K L : nat -> nat -> R),
    Step05_Qtotal B kc ka K L =
    sumN B (fun b => sumN B (fun c =>
      kc b * kc c * K b c
      + (kc b * ka c + ka b * kc c) * L b c
      + ka b * ka c * K b c)).
Proof.
  intros B kc ka K L.
  unfold Step05_Qtotal, Step05_Qww, Step05_Qcross, Step05_Qpp.
  rewrite <- sumN_plus.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros b Hb.
  repeat rewrite <- sumN_plus.
  apply sumN_ext.
  intros c Hc.
  ring.
Qed.
