From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0116_ngq_step05_trace_Q_parameters :
  forall (B : nat) (sigpi2 : R)
         (kc ka rho Delta Ract : nat -> R),
    sigpi2 <> 0 ->
    INR B <> 0 ->
    ( (sumN B (fun b => (kc b * rho b * Delta b) ^ 2)) / INR B
      = (sumN B (fun b => kc b ^ 2 * rho b ^ 2 * Delta b ^ 2)) / INR B )
    /\
    ( (sumN B (fun b => (ka b * rho b * Delta b * Ract b / sigpi2) ^ 2)) / INR B
      = (sumN B (fun b => ka b ^ 2 * rho b ^ 2 * Delta b ^ 2 * Ract b ^ 2 / sigpi2 ^ 2)) / INR B )
    /\
    ( (sumN B (fun b => (kc b * rho b * Delta b) *
                         (ka b * rho b * Delta b * Ract b / sigpi2))) / INR B
      = (sumN B (fun b => kc b * ka b * rho b ^ 2 * Delta b ^ 2 * Ract b / sigpi2)) / INR B ).
Proof.
  intros B sigpi2 kc ka rho Delta Ract Hsig HB.
  repeat match goal with |- _ /\ _ => split end.
  - assert (Hsum :
              sumN B (fun b => (kc b * rho b * Delta b) ^ 2)
              = sumN B (fun b => kc b ^ 2 * rho b ^ 2 * Delta b ^ 2)).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hsum. reflexivity.
  - assert (Hsig_sq : sigpi2 ^ 2 <> 0).
    { intro H0. apply Hsig. nra. }
    assert (Hsum :
              sumN B (fun b => (ka b * rho b * Delta b * Ract b / sigpi2) ^ 2)
              = sumN B (fun b => ka b ^ 2 * rho b ^ 2 * Delta b ^ 2 * Ract b ^ 2 / sigpi2 ^ 2)).
    { apply sumN_ext. intros b Hb.
      field; repeat split; try exact Hsig; try exact Hsig_sq; try lra; try nra. }
    rewrite Hsum. reflexivity.
  - assert (Hsum :
              sumN B (fun b => (kc b * rho b * Delta b) *
                                (ka b * rho b * Delta b * Ract b / sigpi2))
              = sumN B (fun b => kc b * ka b * rho b ^ 2 * Delta b ^ 2 * Ract b / sigpi2)).
    { apply sumN_ext. intros b Hb.
      field; repeat split; try exact Hsig; try lra; try nra. }
    rewrite Hsum. reflexivity.
Qed.
