From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0032_ngq_step07_kernel_span_projection :
  forall (B N : nat) (inv_N : R) (Phi : Mat) (c : Vec) (i : nat),
    sumN B (fun j => gram_from_Phi N inv_N Phi i j * c j)
    = inv_N * sumN N (fun a => Phi i a * sumN B (fun j => Phi j a * c j)).
Proof.
  intros B N inv_N Phi c i.
  unfold gram_from_Phi.
  transitivity
    (inv_N *
     sumN B (fun j => sumN N (fun a => Phi i a * Phi j a) * c j)).
  - rewrite <- (sumN_scale_l B inv_N
                  (fun j => sumN N (fun a => Phi i a * Phi j a) * c j)).
    apply sumN_ext; intros j Hj; ring.
  - apply (f_equal (fun x : R => inv_N * x)).
    transitivity
      (sumN B (fun j => sumN N (fun a => (Phi i a * Phi j a) * c j))).
    + apply sumN_ext; intros j Hj.
      rewrite <- (sumN_scale_r N (c j) (fun a => Phi i a * Phi j a)).
      reflexivity.
    + transitivity
        (sumN N (fun a => sumN B (fun j => (Phi i a * Phi j a) * c j))).
      * apply sumN_comm.
      * apply sumN_ext; intros a Ha.
        rewrite <- (sumN_scale_l B (Phi i a) (fun j => Phi j a * c j)).
        apply sumN_ext; intros j Hj; ring.
Qed.
