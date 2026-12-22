From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0111_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    sumN S_cnt (fun k => gram_from_Phi N (inv_sN * inv_sN) Phi i k * c k)
    =
    inv_sN *
      sumN N (fun a =>
        Phi i a * (inv_sN * sumN S_cnt (fun k => Phi k a * c k))).
Proof.
  intros N S_cnt inv_sN Phi c i.
  assert (HL1 :
    sumN S_cnt (fun k => gram_from_Phi N (inv_sN * inv_sN) Phi i k * c k)
    =
    sumN S_cnt (fun k =>
      (inv_sN * inv_sN) *
      ((sumN N (fun a => Phi i a * Phi k a)) * c k))).
  { apply sumN_ext. intros k Hk. unfold gram_from_Phi. ring. }
  rewrite HL1.
  rewrite (sumN_scale_l S_cnt (inv_sN * inv_sN)
    (fun k => (sumN N (fun a => Phi i a * Phi k a)) * c k)).
  assert (HR :
    inv_sN *
      sumN N (fun a =>
        Phi i a * (inv_sN * sumN S_cnt (fun k => Phi k a * c k)))
    =
    (inv_sN * inv_sN) *
      sumN N (fun a =>
        Phi i a * sumN S_cnt (fun k => Phi k a * c k))).
  { assert (H1 :
      sumN N (fun a =>
        Phi i a * (inv_sN * sumN S_cnt (fun k => Phi k a * c k)))
      =
      inv_sN *
        sumN N (fun a =>
          Phi i a * sumN S_cnt (fun k => Phi k a * c k))).
    { rewrite <- (sumN_scale_l N inv_sN
          (fun a => Phi i a * sumN S_cnt (fun k => Phi k a * c k))).
      apply sumN_ext. intros a Ha. ring. }
    rewrite H1. ring.
  }
  rewrite HR.
  assert (HT :
    sumN N (fun a =>
      Phi i a * sumN S_cnt (fun k => Phi k a * c k))
    =
    sumN S_cnt (fun k =>
      (sumN N (fun a => Phi i a * Phi k a)) * c k)).
  { transitivity
      (sumN N (fun a =>
        sumN S_cnt (fun k => Phi i a * (Phi k a * c k)))).
    - apply sumN_ext. intros a Ha.
      rewrite <- (sumN_scale_l S_cnt (Phi i a)
        (fun k => Phi k a * c k)).
      apply sumN_ext. intros k Hk. ring.
    - rewrite (sumN_comm N S_cnt
        (fun a k => Phi i a * (Phi k a * c k))).
      apply sumN_ext. intros k Hk.
      rewrite <- (sumN_scale_r N (c k)
        (fun a => Phi i a * Phi k a)).
      apply sumN_ext. intros a Ha. ring.
  }
  rewrite HT.
  reflexivity.
Qed.
