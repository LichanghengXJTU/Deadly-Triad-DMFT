From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0258_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    sumN S_cnt
      (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)
    =
    (inv_sN * inv_sN) *
      sumN N
        (fun j => Phi s j *
          sumN S_cnt (fun t => Phi t j * c t)).
Proof.
  intros N S_cnt inv_sN Phi c s.
  unfold gram_from_Phi.
  transitivity
    (sumN S_cnt
       (fun t => (inv_sN * inv_sN) *
         (sumN N (fun j => Phi s j * Phi t j) * c t))).
  - apply sumN_ext; intros t Ht. ring.
  - rewrite (sumN_scale_l S_cnt (inv_sN * inv_sN)
        (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
    f_equal.
    transitivity
      (sumN S_cnt
        (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t))).
    + apply sumN_ext; intros t Ht.
      rewrite <- (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).
      reflexivity.
    + rewrite (sumN_comm S_cnt N (fun t j => (Phi s j * Phi t j) * c t)).
      apply sumN_ext; intros j Hj.
      transitivity
        (sumN S_cnt (fun t => Phi s j * (Phi t j * c t))).
      * apply sumN_ext; intros t Ht. ring.
      * apply (sumN_scale_l S_cnt (Phi s j) (fun t => Phi t j * c t)).
Qed.
