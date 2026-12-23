From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0152_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) (b : nat),
    (inv_sN * inv_sN) *
      sumN N (fun j => Phi b j * sumN S_cnt (fun c => Phi c j * cw c))
    =
    sumN S_cnt
      (fun c => gram_from_Phi N (inv_sN * inv_sN) Phi b c * cw c).
Proof.
  intros N S_cnt inv_sN Phi cw b.
  unfold gram_from_Phi.
  try unfold dot.
  assert (Hpush :
    sumN N (fun j => Phi b j * sumN S_cnt (fun c => Phi c j * cw c))
    =
    sumN S_cnt (fun c => sumN N (fun j => Phi b j * (Phi c j * cw c)))).
  { transitivity
      (sumN N (fun j => sumN S_cnt (fun c => Phi b j * (Phi c j * cw c)))).
    - apply sumN_ext; intros j Hj.
      symmetry.
      apply sumN_scale_l.
    - apply sumN_comm.
  }
  rewrite Hpush.
  rewrite <- (sumN_scale_l S_cnt (inv_sN * inv_sN)
    (fun c => sumN N (fun j => Phi b j * (Phi c j * cw c)))).
  apply sumN_ext; intros c Hc.
  assert (Hinner :
    sumN N (fun j => Phi b j * (Phi c j * cw c))
    =
    sumN N (fun j => Phi b j * Phi c j) * cw c).
  { transitivity (sumN N (fun j => (Phi b j * Phi c j) * cw c)).
    - apply sumN_ext; intros j Hj; ring.
    - apply sumN_scale_r.
  }
  rewrite Hinner.
  ring.
Qed.
