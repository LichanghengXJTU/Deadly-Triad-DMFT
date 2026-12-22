From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0098_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (b : nat),
    sumN B (fun a => gram_from_Phi N (inv_sN * inv_sN) Phi b a * c a)
    = inv_sN * sumN N
        (fun j => Phi b j * (inv_sN * sumN B (fun a => Phi a j * c a))).
Proof.
  intros N B inv_sN Phi c b.
  unfold gram_from_Phi; simpl.
  transitivity
    ((inv_sN * inv_sN) *
     sumN B (fun a => sumN N (fun j => Phi b j * Phi a j) * c a)).
  { transitivity
      (sumN B (fun a =>
         (inv_sN * inv_sN) *
         (sumN N (fun j => Phi b j * Phi a j) * c a))).
    - apply sumN_ext; intros a Ha; rewrite Rmult_assoc; reflexivity.
    - apply sumN_scale_l. }
  assert (Hscale_inner :
    sumN B (fun a => sumN N (fun j => Phi b j * Phi a j) * c a)
    = sumN B (fun a => sumN N (fun j => Phi b j * Phi a j * c a))).
  { apply sumN_ext; intros a Ha; symmetry; apply sumN_scale_r. }
  rewrite Hscale_inner.
  rewrite (sumN_comm B N (fun a j => Phi b j * Phi a j * c a)).
  assert (Hinner : forall j : nat,
    sumN B (fun a => Phi b j * Phi a j * c a)
    = Phi b j * sumN B (fun a => Phi a j * c a)).
  { intros j.
    transitivity (sumN B (fun a => Phi b j * (Phi a j * c a))).
    - apply sumN_ext; intros a Ha; rewrite Rmult_assoc; reflexivity.
    - apply sumN_scale_l. }
  assert (Hsum_inner :
    sumN N (fun j => sumN B (fun a => Phi b j * Phi a j * c a))
    = sumN N (fun j => Phi b j * sumN B (fun a => Phi a j * c a))).
  { apply sumN_ext; intros j Hj; apply Hinner. }
  rewrite Hsum_inner.
  assert (Hscale_N :
    sumN N (fun j => Phi b j * (inv_sN * sumN B (fun a => Phi a j * c a)))
    = inv_sN *
      sumN N (fun j => Phi b j * sumN B (fun a => Phi a j * c a))).
  { transitivity
      (sumN N (fun j =>
         inv_sN * (Phi b j * sumN B (fun a => Phi a j * c a)))).
    - apply sumN_ext; intros j Hj; ring.
    - apply sumN_scale_l. }
  rewrite Hscale_N.
  rewrite Rmult_assoc.
  reflexivity.
Qed.
