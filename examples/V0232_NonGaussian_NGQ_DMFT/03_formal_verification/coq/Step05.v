From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0232_ngq_step05_trace_Q_parameters :
  forall (B : nat) (kc ka : R) (kern : Mat) (ft atv : Vec),
    INR B <> 0 ->
    ((1 / INR B) *
       sumN B (fun b =>
         sumN B (fun b' => kern b b' * (kc * ft b) * (kc * ft b'))) =
     ((kc * kc) / INR B) *
       sumN B (fun b =>
         sumN B (fun b' => kern b b' * ft b * ft b'))) /\
    ((1 / INR B) *
       sumN B (fun b =>
         sumN B (fun b' => kern b b' * (ka * atv b) * (ka * atv b'))) =
     ((ka * ka) / INR B) *
       sumN B (fun b =>
         sumN B (fun b' => kern b b' * atv b * atv b'))) /\
    ((1 / INR B) *
       sumN B (fun b =>
         sumN B (fun b' => kern b b' * (kc * ft b) * (ka * atv b'))) =
     ((kc * ka) / INR B) *
       sumN B (fun b =>
         sumN B (fun b' => kern b b' * ft b * atv b'))).
Proof.
  intros B kc ka kern ft atv hD.
  repeat match goal with |- _ /\ _ => split end.
  - assert (Hsum :
      sumN B (fun b =>
        sumN B (fun b' => kern b b' * (kc * ft b) * (kc * ft b'))) =
      (kc * kc) *
        sumN B (fun b =>
          sumN B (fun b' => kern b b' * ft b * ft b'))).
    { transitivity
        (sumN B (fun b => (kc * kc) *
          sumN B (fun b' => kern b b' * ft b * ft b'))).
      - apply sumN_ext. intros b Hb.
        rewrite <- sumN_scale_l.
        apply sumN_ext. intros b' Hb'. ring.
      - apply sumN_scale_l. }
    rewrite Hsum.
    field; try exact hD; try lra.
  - assert (Hsum :
      sumN B (fun b =>
        sumN B (fun b' => kern b b' * (ka * atv b) * (ka * atv b'))) =
      (ka * ka) *
        sumN B (fun b =>
          sumN B (fun b' => kern b b' * atv b * atv b'))).
    { transitivity
        (sumN B (fun b => (ka * ka) *
          sumN B (fun b' => kern b b' * atv b * atv b'))).
      - apply sumN_ext. intros b Hb.
        rewrite <- sumN_scale_l.
        apply sumN_ext. intros b' Hb'. ring.
      - apply sumN_scale_l. }
    rewrite Hsum.
    field; try exact hD; try lra.
  - assert (Hsum :
      sumN B (fun b =>
        sumN B (fun b' => kern b b' * (kc * ft b) * (ka * atv b'))) =
      (kc * ka) *
        sumN B (fun b =>
          sumN B (fun b' => kern b b' * ft b * atv b'))).
    { transitivity
        (sumN B (fun b => (kc * ka) *
          sumN B (fun b' => kern b b' * ft b * atv b'))).
      - apply sumN_ext. intros b Hb.
        rewrite <- sumN_scale_l.
        apply sumN_ext. intros b' Hb'. ring.
      - apply sumN_scale_l. }
    rewrite Hsum.
    field; try exact hD; try lra.
Qed.
