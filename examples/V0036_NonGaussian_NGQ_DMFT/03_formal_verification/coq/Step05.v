From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_Q (B : nat) (f g : nat -> R) : R :=
  sumN B (fun b => f b * g b) / INR B.

Theorem v0036_ngq_step05_trace_Q_parameters :
  forall (B : nat) (Fw Fpi Feta : nat -> R),
    INR B <> 0 ->
    step05_Q B Fw Fw + step05_Q B Fpi Fpi + step05_Q B Feta Feta
    + 2 * step05_Q B Fw Fpi + 2 * step05_Q B Fw Feta
    + 2 * step05_Q B Fpi Feta
    = step05_Q B (fun b => Fw b + Fpi b + Feta b)
                 (fun b => Fw b + Fpi b + Feta b).
Proof.
  intros B Fw Fpi Feta HB.
  unfold step05_Q.
  assert (Hnum :
    sumN B (fun b => (Fw b + Fpi b + Feta b) * (Fw b + Fpi b + Feta b))
    = sumN B (fun b =>
        Fw b * Fw b + Fpi b * Fpi b + Feta b * Feta b
        + 2 * (Fw b * Fpi b) + 2 * (Fw b * Feta b)
        + 2 * (Fpi b * Feta b))).
  { apply sumN_ext.
    intros b Hbpos.
    ring. }
  assert (Hex :
    sumN B (fun b =>
        Fw b * Fw b + Fpi b * Fpi b + Feta b * Feta b
        + 2 * (Fw b * Fpi b) + 2 * (Fw b * Feta b)
        + 2 * (Fpi b * Feta b))
    = sumN B (fun b => Fw b * Fw b)
      + sumN B (fun b => Fpi b * Fpi b)
      + sumN B (fun b => Feta b * Feta b)
      + 2 * sumN B (fun b => Fw b * Fpi b)
      + 2 * sumN B (fun b => Fw b * Feta b)
      + 2 * sumN B (fun b => Fpi b * Feta b)).
  { repeat rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    reflexivity. }
  rewrite Hnum, Hex.
  field; exact HB.
Qed.
