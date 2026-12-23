From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0164_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka F h u K : nat -> R),
    (forall b, (b < B)%nat -> kc b = F b) ->
    (forall b, (b < B)%nat -> ka b = 1) ->
    ( (1 / INR B) * sumN B (fun b : nat => (kc b * h b) ^ 2 * K b)
      = (1 / INR B) * sumN B (fun b : nat => kc b ^ 2 * h b ^ 2 * K b) ) /\
    ( (1 / INR B) * sumN B (fun b : nat => (ka b * u b) ^ 2 * K b)
      = (1 / INR B) * sumN B (fun b : nat => ka b ^ 2 * u b ^ 2 * K b) ) /\
    ( (1 / INR B) * sumN B (fun b : nat => (kc b * h b) * (ka b * u b) * K b)
      = (1 / INR B) * sumN B (fun b : nat => kc b * ka b * h b * u b * K b) ) /\
    ( (1 / INR B) * sumN B (fun b : nat => kc b ^ 2 * h b ^ 2 * K b)
      = (1 / INR B) * sumN B (fun b : nat => F b ^ 2 * h b ^ 2 * K b) ) /\
    ( (1 / INR B) * sumN B (fun b : nat => ka b ^ 2 * u b ^ 2 * K b)
      = (1 / INR B) * sumN B (fun b : nat => u b ^ 2 * K b) ) /\
    ( (1 / INR B) * sumN B (fun b : nat => kc b * ka b * h b * u b * K b)
      = (1 / INR B) * sumN B (fun b : nat => F b * h b * u b * K b) ).
Proof.
  intros B kc ka F h u K Hkc Hka.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - replace (sumN B (fun b : nat => (kc b * h b) ^ 2 * K b))
      with (sumN B (fun b : nat => kc b ^ 2 * h b ^ 2 * K b)).
    + reflexivity.
    + apply sumN_ext; intros b Hb; ring.
  - replace (sumN B (fun b : nat => (ka b * u b) ^ 2 * K b))
      with (sumN B (fun b : nat => ka b ^ 2 * u b ^ 2 * K b)).
    + reflexivity.
    + apply sumN_ext; intros b Hb; ring.
  - replace (sumN B (fun b : nat => (kc b * h b) * (ka b * u b) * K b))
      with (sumN B (fun b : nat => kc b * ka b * h b * u b * K b)).
    + reflexivity.
    + apply sumN_ext; intros b Hb; ring.
  - replace (sumN B (fun b : nat => kc b ^ 2 * h b ^ 2 * K b))
      with (sumN B (fun b : nat => F b ^ 2 * h b ^ 2 * K b)).
    + reflexivity.
    + apply sumN_ext; intros b Hb; rewrite (Hkc b Hb); ring.
  - replace (sumN B (fun b : nat => ka b ^ 2 * u b ^ 2 * K b))
      with (sumN B (fun b : nat => u b ^ 2 * K b)).
    + reflexivity.
    + apply sumN_ext; intros b Hb; rewrite (Hka b Hb); ring.
  - replace (sumN B (fun b : nat => kc b * ka b * h b * u b * K b))
      with (sumN B (fun b : nat => F b * h b * u b * K b)).
    + reflexivity.
    + apply sumN_ext; intros b Hb; rewrite (Hkc b Hb), (Hka b Hb); ring.
Qed.
