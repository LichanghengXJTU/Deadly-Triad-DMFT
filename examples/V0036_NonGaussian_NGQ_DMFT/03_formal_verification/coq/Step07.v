From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0036_ngq_step07_kernel_span_projection :
  forall (N : nat) (inv_N : R) (Phi : Mat) (cw : Vec),
    sumN N
      (fun i =>
         sumN N
           (fun j =>
              Phi i j * (gram_from_Phi N inv_N Phi i j * cw j)))
    =
    sumN N
      (fun j =>
         sumN N
           (fun i =>
              Phi i j * (gram_from_Phi N inv_N Phi i j * cw j))).
Proof.
  intros N inv_N Phi cw.
  apply sumN_comm.
Qed.
