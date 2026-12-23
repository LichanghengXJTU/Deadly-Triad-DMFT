From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0263_ngq_step05_trace_Q_parameters :
  forall (B : nat),
    INR B <> 0 ->
    forall (kc ka Feta iNext gamma rho fNext : nat -> R),
      (forall b : nat,
         Feta b = iNext b + gamma b * rho b * kc b - fNext b) ->
      (sumN B (fun b => (kc b + ka b) * (kc b + ka b))
        = sumN B (fun b => kc b * kc b)
          + 2 * sumN B (fun b => kc b * ka b)
          + sumN B (fun b => ka b * ka b))
      /\
      ((sumN B (fun b => (kc b + ka b) * (kc b + ka b))) / INR B
        = (sumN B (fun b => kc b * kc b)) / INR B
          + 2 * ((sumN B (fun b => kc b * ka b)) / INR B)
          + (sumN B (fun b => ka b * ka b)) / INR B)
      /\
      (sumN B (fun b => Feta b * Feta b)
        = sumN B (fun b =>
            (iNext b + gamma b * rho b * kc b - fNext b) *
            (iNext b + gamma b * rho b * kc b - fNext b)))
      /\
      (sumN B (fun b => kc b * Feta b)
        = sumN B (fun b =>
            kc b * (iNext b + gamma b * rho b * kc b - fNext b)))
      /\
      (sumN B (fun b => ka b * Feta b)
        = sumN B (fun b =>
            ka b * (iNext b + gamma b * rho b * kc b - fNext b))).
Proof.
  intros B HB kc ka Feta iNext gamma rho fNext HF.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - assert (Hsq :
        sumN B (fun b => (kc b + ka b) * (kc b + ka b))
        = sumN B (fun b =>
            kc b * kc b + 2 * (kc b * ka b) + ka b * ka b)).
    { apply sumN_ext.
      intros b Hb.
      ring. }
    rewrite Hsq.
    rewrite sumN_plus.
    rewrite sumN_plus.
    rewrite sumN_scale_l.
    ring.
  - assert (Hsq :
        sumN B (fun b => (kc b + ka b) * (kc b + ka b))
        = sumN B (fun b =>
            kc b * kc b + 2 * (kc b * ka b) + ka b * ka b)).
    { apply sumN_ext.
      intros b Hb.
      ring. }
    rewrite Hsq.
    rewrite sumN_plus.
    rewrite sumN_plus.
    rewrite sumN_scale_l.
    field; repeat split; try exact HB; try lra.
  - apply sumN_ext.
    intros b Hb.
    rewrite <- (HF b).
    reflexivity.
  - apply sumN_ext.
    intros b Hb.
    rewrite <- (HF b).
    reflexivity.
  - apply sumN_ext.
    intros b Hb.
    rewrite <- (HF b).
    reflexivity.
Qed.
