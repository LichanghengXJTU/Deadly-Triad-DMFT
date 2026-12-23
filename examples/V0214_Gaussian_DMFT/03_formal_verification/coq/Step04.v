From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0214_step04_gaussian_bilinear_expansion :
  forall (Kvar Jcur g : R) (Kdim : nat) (Kmat : Mat) (q : Vec),
    Kvar <> 0 ->
    ( - (g ^ 2 / (2 * Kvar)) - Jcur * g =
      - ((g + Kvar * Jcur) ^ 2 / (2 * Kvar)) + (1 / 2) * Kvar * Jcur ^ 2 )
    /\
    ( - (1 / 2) * dot Kdim q (fun i => sumN Kdim (fun j => Kmat i j * q j)) =
      - (1 / 2) * sumN Kdim (fun i => sumN Kdim (fun j => Kmat i j * q i * q j)) ).
Proof.
  intros Kvar Jcur g Kdim Kmat q HK.
  repeat match goal with |- _ /\ _ => split end.
  - assert (H2K : 2 * Kvar <> 0) by (intro Hc; apply HK; lra).
    field; repeat split; try lra; try nra; try assumption; try exact H2K.
  - unfold dot.
    assert (Hinner :
      sumN Kdim (fun i => q i * sumN Kdim (fun j => Kmat i j * q j)) =
      sumN Kdim (fun i => sumN Kdim (fun j => Kmat i j * q i * q j))).
    { apply sumN_ext; intros i Hi.
      transitivity (sumN Kdim (fun j => (Kmat i j * q j) * q i)).
      - rewrite sumN_scale_r. ring.
      - apply sumN_ext; intros j Hj. ring. }
    rewrite Hinner. reflexivity.
Qed.
