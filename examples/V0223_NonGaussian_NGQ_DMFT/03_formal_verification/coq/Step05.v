From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0223_ngq_step05_trace_Q_parameters :
  forall (B : nat) (eta_w eta_pi : R)
         (kc ka g h : nat -> R) (K : nat -> nat -> R),
    sumN B (fun b => sumN B (fun b' =>
      (eta_w * kc b * g b + eta_pi * ka b * h b)
      * (eta_w * kc b' * g b' + eta_pi * ka b' * h b')
      * K b b'))
    =
    sumN B (fun b => sumN B (fun b' =>
      (eta_w * kc b * g b) * (eta_w * kc b' * g b') * K b b'))
    + sumN B (fun b => sumN B (fun b' =>
      (eta_pi * ka b * h b) * (eta_pi * ka b' * h b') * K b b'))
    + sumN B (fun b => sumN B (fun b' =>
      ((eta_w * kc b * g b) * (eta_pi * ka b' * h b')
       + (eta_pi * ka b * h b) * (eta_w * kc b' * g b'))
       * K b b')).
Proof.
  intros B eta_w eta_pi kc ka g h K.
  set (A := fun b : nat => eta_w * kc b * g b).
  set (C := fun b : nat => eta_pi * ka b * h b).
  assert (Hinner : forall b : nat,
    (b < B)%nat ->
    sumN B (fun b' => (A b + C b) * (A b' + C b') * K b b')
    = sumN B (fun b' => A b * A b' * K b b')
      + sumN B (fun b' => C b * C b' * K b b')
      + sumN B (fun b' => (A b * C b' + C b * A b') * K b b')).
  { intros b Hb.
    transitivity
      (sumN B (fun b' =>
        (A b * A b' * K b b' + C b * C b' * K b b')
        + (A b * C b' + C b * A b') * K b b')).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite sumN_plus.
    rewrite sumN_plus.
    reflexivity. }
  transitivity
    (sumN B (fun b =>
      (sumN B (fun b' => A b * A b' * K b b')
       + sumN B (fun b' => C b * C b' * K b b'))
      + sumN B (fun b' => (A b * C b' + C b * A b') * K b b'))).
  { apply sumN_ext. intros b Hb. apply Hinner. exact Hb. }
  rewrite sumN_plus.
  rewrite sumN_plus.
  reflexivity.
Qed.
