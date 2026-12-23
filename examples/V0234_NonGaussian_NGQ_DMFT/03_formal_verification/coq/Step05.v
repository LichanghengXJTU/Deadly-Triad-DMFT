From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0234_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka rho Delta Ract sigpi2 : nat -> R),
    (forall b, (b < B)%nat -> sigpi2 b <> 0) ->
    sumN B (fun b => (kc b * (rho b * Delta b)) *
                      (kc b * (rho b * Delta b)))
      = sumN B (fun b => (kc b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) /\
    sumN B (fun b => (ka b * (rho b * Delta b * Ract b / sigpi2 b)) *
                      (ka b * (rho b * Delta b * Ract b / sigpi2 b)))
      = sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 *
                          (Ract b) ^ 2 / (sigpi2 b) ^ 2) /\
    sumN B (fun b => (kc b * (rho b * Delta b)) *
                      (ka b * (rho b * Delta b * Ract b / sigpi2 b)))
      = sumN B (fun b => (kc b) * (ka b) * (rho b) ^ 2 *
                          (Delta b) ^ 2 * (Ract b) / (sigpi2 b)).
Proof.
  intros B kc ka rho Delta Ract sigpi2 Hnz.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply sumN_ext.
    intros b Hb.
    ring.
  - apply sumN_ext.
    intros b Hb.
    pose proof (Hnz b Hb) as Hsb.
    field.
    repeat split; try exact Hsb; try lra.
  - apply sumN_ext.
    intros b Hb.
    pose proof (Hnz b Hb) as Hsb.
    field.
    repeat split; try exact Hsb; try lra.
Qed.
