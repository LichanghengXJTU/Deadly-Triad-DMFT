From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0124_ngq_step07_kernel_span_projection :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (w c : Vec),
    inv_sN <> 0 ->
    (forall i,
      sumN N (fun k => Phi i k * sumN N (fun j => Phi j k * c j))
      = (1 / inv_sN) * sumN N (fun k => Phi i k * w k)) ->
    forall i,
      inv_sN * sumN N (fun k => Phi i k * w k)
      = sumN N (fun j => gram_from_Phi N (inv_sN * inv_sN) Phi i j * c j).
Proof.
  intros N inv_sN Phi w c Hinv Hcoeff i.
  unfold gram_from_Phi.
  assert (Hgram :
    sumN N (fun j => sumN N (fun k => Phi i k * Phi j k) * c j)
    = sumN N (fun k => Phi i k * sumN N (fun j => Phi j k * c j))).
  { transitivity (sumN N (fun j => sumN N (fun k => (Phi i k * Phi j k) * c j))).
    - apply sumN_ext; intros j Hj.
      symmetry.
      apply sumN_scale_r.
    - rewrite (sumN_comm N N (fun j k => (Phi i k * Phi j k) * c j)).
      apply sumN_ext; intros k Hk.
      transitivity (sumN N (fun j => Phi i k * (Phi j k * c j))).
      + apply sumN_ext; intros j Hj; ring.
      + apply sumN_scale_l.
  }
  assert (Hscale :
    sumN N (fun j => ((inv_sN * inv_sN) * sumN N (fun k => Phi i k * Phi j k)) * c j)
    = (inv_sN * inv_sN) * sumN N (fun j => sumN N (fun k => Phi i k * Phi j k) * c j)).
  { transitivity (sumN N (fun j => (inv_sN * inv_sN) * (sumN N (fun k => Phi i k * Phi j k) * c j))).
    - apply sumN_ext; intros j Hj; ring.
    - apply sumN_scale_l.
  }
  rewrite Hscale.
  rewrite Hgram.
  rewrite (Hcoeff i).
  field.
  exact Hinv.
Qed.
