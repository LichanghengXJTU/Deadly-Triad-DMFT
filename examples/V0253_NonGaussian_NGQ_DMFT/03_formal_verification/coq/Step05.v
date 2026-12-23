From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0253_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka Kww Kpp Kwp : nat -> R),
    sumN B (fun b : nat =>
      kc b * Kww b * kc b +
      ka b * Kwp b * kc b +
      kc b * Kwp b * ka b +
      ka b * Kpp b * ka b)
    =
    sumN B (fun b : nat => kc b * kc b * Kww b) +
    sumN B (fun b : nat => ka b * ka b * Kpp b) +
    2 * sumN B (fun b : nat => kc b * ka b * Kwp b).
Proof.
  intros B kc ka Kww Kpp Kwp.
  assert (Hfactor :
    sumN B (fun b : nat =>
      kc b * Kww b * kc b +
      ka b * Kwp b * kc b +
      kc b * Kwp b * ka b +
      ka b * Kpp b * ka b)
    =
    sumN B (fun b : nat =>
      (kc b * kc b * Kww b) +
      ((ka b * ka b * Kpp b) +
       2 * (kc b * ka b * Kwp b)))).
  { apply sumN_ext. intros b Hb. ring. }
  rewrite Hfactor.
  rewrite sumN_plus.
  rewrite sumN_plus.
  rewrite sumN_scale_l.
  ring.
Qed.
