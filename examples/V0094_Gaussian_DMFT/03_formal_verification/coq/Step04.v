From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0094_step04_gaussian_bilinear_expansion :
  forall (g Kvar Jcurr : R) (Kmat : nat -> nat -> R) (J : nat -> R),
    Kvar <> 0 ->
    ( - g ^ 2 / (2 * Kvar) - Jcurr * g =
      - (g + Kvar * Jcurr) ^ 2 / (2 * Kvar) + (1 / 2) * Kvar * Jcurr ^ 2 )
    /\
    ( - (1 / 2) * dot 3 (fun i => J i)
          (fun i => sumN 3 (fun j => Kmat i j * J j)) =
      - (1 / 2) * sumN 3 (fun i => sumN 3 (fun j => J i * Kmat i j * J j)) ).
Proof.
  intros g Kvar Jcurr Kmat J HK.
  assert (H2K : 2 * Kvar <> 0) by (intro Hc; apply HK; lra).
  repeat match goal with |- _ /\ _ => split end.
  - field; repeat split; try lra; try nra; try exact HK; try exact H2K.
  - unfold dot.
    assert (H : sumN 3 (fun i => J i * sumN 3 (fun j => Kmat i j * J j)) =
                sumN 3 (fun i => sumN 3 (fun j => J i * Kmat i j * J j))).
    { apply sumN_ext; intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext; intros j Hj.
      ring. }
    rewrite H.
    reflexivity.
Qed.
