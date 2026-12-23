From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0166_ngq_step07_kernel_span_projection :
  forall (B N : nat) (inv_N : R) (Phi : Mat) (c a : Vec),
    sumN B (fun i => a i * sumN B (fun j => gram_from_Phi N inv_N Phi i j * c j))
    = sumN B (fun j => c j * sumN B (fun i => a i * gram_from_Phi N inv_N Phi i j)).
Proof.
  intros B N inv_N Phi c a.
  assert (H1 :
    sumN B (fun i => a i * sumN B (fun j => gram_from_Phi N inv_N Phi i j * c j))
    = sumN B (fun i => sumN B (fun j => a i * (gram_from_Phi N inv_N Phi i j * c j)))).
  { apply sumN_ext; intros i Hi. symmetry. apply sumN_scale_l. }
  rewrite H1.
  rewrite (sumN_comm B B (fun i j => a i * (gram_from_Phi N inv_N Phi i j * c j))).
  apply sumN_ext; intros j Hj.
  rewrite <- sumN_scale_l.
  apply sumN_ext; intros i Hi.
  ring.
Qed.
