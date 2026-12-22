From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_Qww (B : nat) (invB2 : R) (K : nat -> nat -> R) (kc : nat -> R) : R :=
  invB2 * sumN B (fun b => sumN B (fun b' => (kc b * K b b') * kc b')).

Definition step05_Qpp (B : nat) (invB2 : R) (K : nat -> nat -> R) (ka : nat -> R) : R :=
  invB2 * sumN B (fun b => sumN B (fun b' => (ka b * K b b') * ka b')).

Definition step05_Qwp (B : nat) (invB2 : R) (K : nat -> nat -> R) (kc ka : nat -> R) : R :=
  invB2 * sumN B (fun b => sumN B (fun b' => (kc b * K b b') * ka b')).

Definition step05_Qpw (B : nat) (invB2 : R) (K : nat -> nat -> R) (kc ka : nat -> R) : R :=
  invB2 * sumN B (fun b => sumN B (fun b' => (ka b * K b b') * kc b')).

Definition step05_Qww_grouped (B : nat) (invB2 : R) (K : nat -> nat -> R) (kc : nat -> R) : R :=
  invB2 * sumN B (fun b => sumN B (fun b' => kc b * kc b' * K b b')).

Definition step05_Qpp_grouped (B : nat) (invB2 : R) (K : nat -> nat -> R) (ka : nat -> R) : R :=
  invB2 * sumN B (fun b => sumN B (fun b' => ka b * ka b' * K b b')).

Definition step05_Qwp_grouped (B : nat) (invB2 : R) (K : nat -> nat -> R) (kc ka : nat -> R) : R :=
  invB2 * sumN B (fun b => sumN B (fun b' => kc b * ka b' * K b b')).

Theorem v0125_ngq_step05_trace_Q_parameters :
  forall (B : nat) (invB2 : R) (K : nat -> nat -> R) (kc ka : nat -> R),
    (forall b b', (b < B)%nat -> (b' < B)%nat -> K b b' = K b' b) ->
    step05_Qww B invB2 K kc = step05_Qww_grouped B invB2 K kc /\
    step05_Qpp B invB2 K ka = step05_Qpp_grouped B invB2 K ka /\
    step05_Qwp B invB2 K kc ka = step05_Qwp_grouped B invB2 K kc ka /\
    step05_Qwp B invB2 K kc ka = step05_Qpw B invB2 K kc ka.
Proof.
  intros B invB2 K kc ka HK.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - unfold step05_Qww, step05_Qww_grouped.
    f_equal.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros bp Hbp.
    ring.
  - unfold step05_Qpp, step05_Qpp_grouped.
    f_equal.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros bp Hbp.
    ring.
  - unfold step05_Qwp, step05_Qwp_grouped.
    f_equal.
    apply sumN_ext; intros b Hb.
    apply sumN_ext; intros bp Hbp.
    ring.
  - unfold step05_Qwp, step05_Qpw.
    f_equal.
    rewrite sumN_comm.
    apply sumN_ext; intros i Hi.
    apply sumN_ext; intros j Hj.
    rewrite (HK j i Hj Hi).
    ring.
Qed.
