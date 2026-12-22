From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0020_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka h u : nat -> R),
    ((1 / INR B) * sumN B (fun b => kc b ^ 2 * h b ^ 2)
       = (1 / INR B) * sumN B (fun b => (kc b * h b) ^ 2)) /\
    ((1 / INR B) * sumN B (fun b => kc b * ka b * h b * u b)
       = (1 / INR B) * sumN B (fun b => (kc b * h b) * (ka b * u b))) /\
    ((1 / INR B) * sumN B (fun b => ka b ^ 2 * u b ^ 2)
       = (1 / INR B) * sumN B (fun b => (ka b * u b) ^ 2)) /\
    ((1 / INR B) * sumN B (fun b => kc b * ka b * h b * u b)
       = (1 / INR B) * sumN B (fun b => (ka b * u b) * (kc b * h b))).
Proof.
  intros B kc ka h u.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - assert (Hs : sumN B (fun b => kc b ^ 2 * h b ^ 2)
                   = sumN B (fun b => (kc b * h b) ^ 2)).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hs. reflexivity.
  - assert (Hs : sumN B (fun b => kc b * ka b * h b * u b)
                   = sumN B (fun b => (kc b * h b) * (ka b * u b))).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hs. reflexivity.
  - assert (Hs : sumN B (fun b => ka b ^ 2 * u b ^ 2)
                   = sumN B (fun b => (ka b * u b) ^ 2)).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hs. reflexivity.
  - assert (Hs : sumN B (fun b => kc b * ka b * h b * u b)
                   = sumN B (fun b => (ka b * u b) * (kc b * h b))).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hs. reflexivity.
Qed.
