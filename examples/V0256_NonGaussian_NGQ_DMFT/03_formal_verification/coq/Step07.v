From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0256_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_N : R) (Phi : Mat) (c : Vec) (r : nat),
    sumN S_cnt (fun i => gram_from_Phi N inv_N Phi r i * c i) =
    inv_N * sumN N (fun j => Phi r j * sumN S_cnt (fun i => Phi i j * c i)).
Proof.
  intros N S_cnt inv_N Phi c r.
  unfold gram_from_Phi.
  assert (Hrew : forall i : nat,
      inv_N * sumN N (fun k : nat => Phi r k * Phi i k) * c i =
      sumN N (fun k : nat => inv_N * (Phi r k * Phi i k) * c i)).
  { intros i.
    transitivity (inv_N * (sumN N (fun k : nat => Phi r k * Phi i k) * c i)).
    - ring.
    - rewrite <- sumN_scale_r.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros k Hk.
      ring. }
  assert (Houter :
      sumN S_cnt (fun i => inv_N * sumN N (fun k => Phi r k * Phi i k) * c i) =
      sumN S_cnt (fun i => sumN N (fun k => inv_N * (Phi r k * Phi i k) * c i))).
  { apply sumN_ext.
    intros i Hi.
    apply Hrew. }
  rewrite Houter.
  rewrite sumN_comm.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  transitivity ((inv_N * Phi r j) * sumN S_cnt (fun i => Phi i j * c i)).
  { rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros i Hi.
    ring. }
  { ring. }
Qed.
