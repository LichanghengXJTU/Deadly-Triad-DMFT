From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0060_ngq_step07_kernel_span_projection :
  forall (N B : nat) (inv_sN : R) (Phi : Mat) (c : nat -> R) (i : nat),
    inv_sN * dot N (Phi i)
      (fun k => inv_sN * sumN B (fun j => c j * Phi j k))
    = sumN B
        (fun j => gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j).
Proof.
  intros N B inv_sN Phi c i.
  unfold gram_from_Phi.
  unfold dot.
  assert (H1 :
    sumN N (fun k => Phi i k *
      (inv_sN * sumN B (fun j => c j * Phi j k)))
    = inv_sN *
      sumN N (fun k => Phi i k *
        sumN B (fun j => c j * Phi j k))).
  { rewrite <- sumN_scale_l.
    apply sumN_ext; intros k Hk; ring. }
  transitivity
    ((inv_sN * inv_sN) *
      sumN N (fun k => Phi i k *
        sumN B (fun j => c j * Phi j k))).
  { rewrite H1. ring. }
  assert (HS :
    sumN N (fun k => Phi i k *
      sumN B (fun j => c j * Phi j k))
    = sumN N (fun k =>
        sumN B (fun j => (Phi i k * Phi j k) * c j))).
  { apply sumN_ext; intros k Hk.
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros j Hj; ring. }
  rewrite HS.
  rewrite (sumN_comm N B
    (fun k j => (Phi i k * Phi j k) * c j)).
  rewrite <- sumN_scale_l.
  apply sumN_ext; intros j Hj.
  rewrite sumN_scale_r.
  ring.
Qed.
