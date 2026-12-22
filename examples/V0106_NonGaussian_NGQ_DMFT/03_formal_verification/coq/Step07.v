From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0106_ngq_step07_kernel_span_projection :
  forall (N : nat) (inv_N : R) (Phi : Mat) (c d : Vec),
    dot N c (fun i => sumN N (fun j => gram_from_Phi N inv_N Phi i j * d j))
    = sumN N (fun j =>
        sumN N (fun i => c i * (gram_from_Phi N inv_N Phi i j * d j))).
Proof.
  intros N inv_N Phi c d.
  unfold dot.
  assert (Hmid :
    sumN N (fun i => c i * sumN N (fun j => gram_from_Phi N inv_N Phi i j * d j))
    = sumN N (fun i =>
        sumN N (fun j => c i * (gram_from_Phi N inv_N Phi i j * d j)))).
  { apply sumN_ext.
    intros i Hi.
    rewrite <- sumN_scale_l.
    reflexivity. }
  rewrite Hmid.
  rewrite sumN_comm.
  reflexivity.
Qed.
