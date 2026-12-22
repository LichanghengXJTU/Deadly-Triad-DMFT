From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0126_ngq_step07_kernel_span_projection :
  forall (Ns Nf : nat) (inv_N : R) (Phi : Mat) (c : Vec) (i : nat),
    sumN Nf (fun k => Phi i k * (inv_N * sumN Ns (fun j => Phi j k * c j)))
    = sumN Ns (fun j => gram_from_Phi Nf inv_N Phi i j * c j).
Proof.
  intros Ns Nf inv_N Phi c i.
  unfold gram_from_Phi, dot.
  transitivity
    (sumN Nf (fun k =>
       sumN Ns (fun j => inv_N * (Phi i k * Phi j k) * c j))).
  - apply sumN_ext; intros k Hk.
    rewrite <- (sumN_scale_l Ns inv_N (fun j => Phi j k * c j)).
    rewrite <- (sumN_scale_l Ns (Phi i k)
                  (fun j => inv_N * (Phi j k * c j))).
    apply sumN_ext; intros j Hj.
    ring.
  - rewrite sumN_comm.
    apply sumN_ext; intros j Hj.
    rewrite (sumN_scale_r Nf (c j)
               (fun k => inv_N * (Phi i k * Phi j k))).
    rewrite (sumN_scale_l Nf inv_N
               (fun k => Phi i k * Phi j k)).
    ring.
Qed.
