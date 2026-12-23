From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0259_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    sumN N
      (fun k =>
        (inv_sN * Phi s k) *
        sumN S_cnt (fun t => (inv_sN * Phi t k) * c t))
    =
    sumN S_cnt
      (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N S_cnt inv_sN Phi c s.
  unfold gram_from_Phi.
  assert (HL :
    sumN N
      (fun k =>
        (inv_sN * Phi s k) *
        sumN S_cnt (fun t => (inv_sN * Phi t k) * c t))
    =
    sumN N
      (fun k =>
        sumN S_cnt
          (fun t =>
            (inv_sN * Phi s k) * ((inv_sN * Phi t k) * c t)))).
  { apply sumN_ext; intros k Hk. symmetry. apply sumN_scale_l. }
  rewrite HL.
  rewrite (sumN_comm N S_cnt
    (fun k t =>
      (inv_sN * Phi s k) * ((inv_sN * Phi t k) * c t))).
  apply sumN_ext; intros t Ht.
  transitivity
    (sumN N
      (fun k =>
        ((inv_sN * inv_sN) * (Phi s k * Phi t k)) * c t)).
  { apply sumN_ext; intros k Hk. ring. }
  rewrite sumN_scale_r.
  rewrite sumN_scale_l.
  reflexivity.
Qed.
