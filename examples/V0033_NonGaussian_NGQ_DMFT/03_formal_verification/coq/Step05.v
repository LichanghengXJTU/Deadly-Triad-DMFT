From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0033_ngq_step05_trace_Q_parameters :
  forall (B : nat) (sig_pi ka : R)
         (rho Delta Rvec F c d : nat -> R),
    INR B <> 0 ->
    sig_pi <> 0 ->
    (forall b : nat, (b < B)%nat -> c b = rho b * Delta b) ->
    (forall b : nat, (b < B)%nat -> d b = rho b * Delta b * Rvec b / (sig_pi ^ 2)) ->
    ((1 / INR B) * sumN B (fun b : nat => (F b * c b) ^ 2) =
     (1 / INR B) * sumN B (fun b : nat => F b ^ 2 * c b ^ 2)) /\
    ((1 / INR B) * sumN B (fun b : nat => (ka * d b) ^ 2) =
     (1 / INR B) * sumN B (fun b : nat => ka ^ 2 * d b ^ 2)) /\
    ((1 / INR B) * sumN B (fun b : nat => (F b * c b) * (ka * d b)) =
     (1 / INR B) * sumN B (fun b : nat => F b * ka * c b * d b)) /\
    ((1 / INR B) * sumN B (fun b : nat => (F b * c b) ^ 2 + (ka * d b) ^ 2) =
     (1 / INR B) * (sumN B (fun b : nat => F b ^ 2 * c b ^ 2) +
                    sumN B (fun b : nat => ka ^ 2 * d b ^ 2))).
Proof.
  intros B sig_pi ka rho Delta Rvec F c d HBN Hsig Hc Hd.
  repeat match goal with |- _ /\ _ => split end.
  - assert (H1 : sumN B (fun b : nat => (F b * c b) ^ 2) =
                   sumN B (fun b : nat => F b ^ 2 * c b ^ 2))
      by (apply sumN_ext; intros b Hb; ring).
    rewrite H1; reflexivity.
  - assert (H2 : sumN B (fun b : nat => (ka * d b) ^ 2) =
                   sumN B (fun b : nat => ka ^ 2 * d b ^ 2))
      by (apply sumN_ext; intros b Hb; ring).
    rewrite H2; reflexivity.
  - assert (H3 : sumN B (fun b : nat => (F b * c b) * (ka * d b)) =
                   sumN B (fun b : nat => F b * ka * c b * d b))
      by (apply sumN_ext; intros b Hb; ring).
    rewrite H3; reflexivity.
  - assert (H1 : sumN B (fun b : nat => (F b * c b) ^ 2) =
                   sumN B (fun b : nat => F b ^ 2 * c b ^ 2))
      by (apply sumN_ext; intros b Hb; ring).
    assert (H2 : sumN B (fun b : nat => (ka * d b) ^ 2) =
                   sumN B (fun b : nat => ka ^ 2 * d b ^ 2))
      by (apply sumN_ext; intros b Hb; ring).
    rewrite sumN_plus.
    rewrite H1, H2.
    reflexivity.
Qed.
