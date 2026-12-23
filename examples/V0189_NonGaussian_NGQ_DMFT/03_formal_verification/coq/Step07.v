From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0189_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : nat -> R) (s : nat),
    inv_sN *
      sumN N (fun k => Phi s k * sumN S_cnt (fun t => Phi t k * c t))
    = sumN S_cnt
        (fun t => gram_from_Phi N inv_sN Phi s t * c t).
Proof.
  intros N S_cnt inv_sN Phi c s.
  unfold gram_from_Phi.
  assert (Hinner :
    sumN N (fun k => Phi s k * sumN S_cnt (fun t => Phi t k * c t))
    = sumN N (fun k => sumN S_cnt (fun t => Phi s k * (Phi t k * c t)))).
  { apply sumN_ext. intros k Hk.
    rewrite <- (sumN_scale_l S_cnt (Phi s k) (fun t => Phi t k * c t)).
    reflexivity. }
  rewrite Hinner.
  rewrite sumN_comm.
  rewrite <- (sumN_scale_l S_cnt inv_sN
                (fun t => sumN N (fun k => Phi s k * (Phi t k * c t)))).
  apply sumN_ext.
  intros t Ht.
  assert (Heq :
    sumN N (fun k => Phi s k * (Phi t k * c t))
    = sumN N (fun k => (Phi s k * Phi t k) * c t)).
  { apply sumN_ext. intros k Hk. ring. }
  rewrite Heq.
  rewrite (sumN_scale_r N (c t) (fun k => Phi s k * Phi t k)).
  ring.
Qed.
