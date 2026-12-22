From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0086_ngq_step05_trace_Q_parameters :
  forall (B N : nat) (x kc ka : nat -> R) (Jw Jpi : nat -> Vec),
    sumN B (fun b =>
      sumN B (fun c =>
        x b * x c *
        dot N
          (fun j => kc b * Jw b j + ka b * Jpi b j)
          (fun j => kc c * Jw c j + ka c * Jpi c j)))
    =
    sumN B (fun b =>
      sumN B (fun c =>
        x b * x c *
        (kc b * kc c * dot N (Jw b) (Jw c)
         + kc b * ka c * dot N (Jw b) (Jpi c)
         + ka b * kc c * dot N (Jpi b) (Jw c)
         + ka b * ka c * dot N (Jpi b) (Jpi c)))).
Proof.
  intros B N x kc ka Jw Jpi.
  apply sumN_ext.
  intros b Hb.
  apply sumN_ext.
  intros c Hc.
  assert (Hdot :
    dot N
      (fun j => kc b * Jw b j + ka b * Jpi b j)
      (fun j => kc c * Jw c j + ka c * Jpi c j)
    =
    kc b * kc c * dot N (Jw b) (Jw c)
    + kc b * ka c * dot N (Jw b) (Jpi c)
    + ka b * kc c * dot N (Jpi b) (Jw c)
    + ka b * ka c * dot N (Jpi b) (Jpi c)).
  { unfold dot.
    transitivity
      (sumN N (fun j =>
        kc b * kc c * (Jw b j * Jw c j)
        + kc b * ka c * (Jw b j * Jpi c j)
        + ka b * kc c * (Jpi b j * Jw c j)
        + ka b * ka c * (Jpi b j * Jpi c j))).
    - apply sumN_ext.
      intros j Hj.
      ring.
    - repeat rewrite sumN_plus.
      repeat rewrite sumN_scale_l.
      ring.
  }
  rewrite Hdot.
  ring.
Qed.
