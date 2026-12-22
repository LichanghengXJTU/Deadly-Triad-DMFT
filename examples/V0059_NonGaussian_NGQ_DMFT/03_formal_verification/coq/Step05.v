From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0059_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kw kp kc ka : nat -> R) (K : nat -> nat -> R),
    (sumN B (fun b => sumN B (fun b' =>
        (kw b * kc b) * (kw b' * kc b') * K b b'))
      = sumN B (fun b => (kw b * kc b) *
          sumN B (fun b' => (kw b' * kc b') * K b b')))
    /\
    (sumN B (fun b => sumN B (fun b' =>
        (kp b * ka b) * (kp b' * ka b') * K b b'))
      = sumN B (fun b => (kp b * ka b) *
          sumN B (fun b' => (kp b' * ka b') * K b b')))
    /\
    (sumN B (fun b => sumN B (fun b' =>
        (kw b * kc b) * (kp b' * ka b') * K b b'))
      = sumN B (fun b => (kw b * kc b) *
          sumN B (fun b' => (kp b' * ka b') * K b b'))).
Proof.
  intros B kw kp kc ka K.
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext; intros b Hb.
    transitivity
      (sumN B (fun b' =>
         (kw b * kc b) * ((kw b' * kc b') * K b b'))).
    { apply sumN_ext; intros b' Hb'; ring. }
    rewrite sumN_scale_l.
    reflexivity.
  - apply sumN_ext; intros b Hb.
    transitivity
      (sumN B (fun b' =>
         (kp b * ka b) * ((kp b' * ka b') * K b b'))).
    { apply sumN_ext; intros b' Hb'; ring. }
    rewrite sumN_scale_l.
    reflexivity.
  - apply sumN_ext; intros b Hb.
    transitivity
      (sumN B (fun b' =>
         (kw b * kc b) * ((kp b' * ka b') * K b b'))).
    { apply sumN_ext; intros b' Hb'; ring. }
    rewrite sumN_scale_l.
    reflexivity.
Qed.
