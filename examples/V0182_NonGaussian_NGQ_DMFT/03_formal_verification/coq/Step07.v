From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0182_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s0 : nat),
    sumN N (fun i =>
      (inv_sN * Phi s0 i) *
      (inv_sN * sumN S_cnt (fun t => Phi t i * c t)))
    =
    sumN S_cnt (fun t =>
      gram_from_Phi N (inv_sN * inv_sN) Phi s0 t * c t).
Proof.
  intros N S_cnt inv_sN Phi c s0.
  assert (H1 :
    sumN N (fun i =>
      (inv_sN * Phi s0 i) *
      (inv_sN * sumN S_cnt (fun t => Phi t i * c t)))
    =
    sumN N (fun i =>
      sumN S_cnt (fun t =>
        (inv_sN * inv_sN) * (Phi s0 i * (Phi t i * c t))))).
  {
    apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_l S_cnt inv_sN (fun t => Phi t i * c t)).
    rewrite <- (sumN_scale_l S_cnt (inv_sN * Phi s0 i)
      (fun t => inv_sN * (Phi t i * c t))).
    apply sumN_ext; intros t Ht.
    ring.
  }
  rewrite H1.
  rewrite (sumN_comm N S_cnt (fun i t =>
    (inv_sN * inv_sN) * (Phi s0 i * (Phi t i * c t)))).
  apply sumN_ext; intros t Ht.
  unfold gram_from_Phi.
  assert (H_inner_body :
    sumN N (fun i =>
      (inv_sN * inv_sN) * (Phi s0 i * (Phi t i * c t)))
    =
    sumN N (fun i =>
      ((inv_sN * inv_sN) * Phi s0 i * Phi t i) * c t)).
  { apply sumN_ext; intros i Hi; ring. }
  rewrite H_inner_body.
  rewrite (sumN_scale_r N (c t) (fun i => (inv_sN * inv_sN) * Phi s0 i * Phi t i)).
  assert (H_inner_scale :
    sumN N (fun i => (inv_sN * inv_sN) * Phi s0 i * Phi t i)
    =
    (inv_sN * inv_sN) * sumN N (fun j => Phi s0 j * Phi t j)).
  {
    assert (H_inner_assoc :
      sumN N (fun i => (inv_sN * inv_sN) * Phi s0 i * Phi t i)
      =
      sumN N (fun i => (inv_sN * inv_sN) * (Phi s0 i * Phi t i))).
    { apply sumN_ext; intros i Hi; ring. }
    rewrite H_inner_assoc.
    apply (sumN_scale_l N (inv_sN * inv_sN) (fun i => Phi s0 i * Phi t i)).
  }
  rewrite H_inner_scale.
  reflexivity.
Qed.
