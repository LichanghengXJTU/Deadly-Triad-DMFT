From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0218_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka sigpi : R)
         (rho Delta F Ract : nat -> R),
    0 < INR B ->
    0 < sigpi ->
    (sumN B (fun b : nat =>
       (1 / INR B) * (kc * rho b * Delta b) ^ 2)
     = sumN B (fun b : nat =>
       (kc ^ 2 / INR B) * rho b ^ 2 * Delta b ^ 2))
    /\
    (sumN B (fun b : nat =>
       (1 / INR B) *
          (ka * F b * rho b * Delta b * Ract b / sigpi ^ 2) ^ 2)
     = sumN B (fun b : nat =>
       (ka ^ 2 / INR B) * F b ^ 2 * rho b ^ 2 * Delta b ^ 2 *
          Ract b ^ 2 / sigpi ^ 4))
    /\
    (sumN B (fun b : nat =>
       (1 / INR B) * (kc * rho b * Delta b) *
          (ka * F b * rho b * Delta b * Ract b / sigpi ^ 2))
     = sumN B (fun b : nat =>
       (kc * ka / INR B) * F b * rho b ^ 2 * Delta b ^ 2 *
          Ract b / sigpi ^ 2)).
Proof.
  intros B kc ka sigpi rho Delta F Ract HB Hsig.
  assert (HB_nz : INR B <> 0) by (apply Rgt_not_eq; exact HB).
  assert (Hsig_nz : sigpi <> 0) by (apply Rgt_not_eq; exact Hsig).
  assert (Hsig2 : sigpi ^ 2 <> 0) by (apply Rgt_not_eq; nra).
  assert (Hsig4 : sigpi ^ 4 <> 0) by (apply Rgt_not_eq; nra).
  repeat match goal with |- _ /\ _ => split end.
  - apply sumN_ext. intros b Hb.
    field; repeat split; try assumption; try lra; try nra.
  - apply sumN_ext. intros b Hb.
    field; repeat split; try assumption; try lra; try nra.
  - apply sumN_ext. intros b Hb.
    field; repeat split; try assumption; try lra; try nra.
Qed.
