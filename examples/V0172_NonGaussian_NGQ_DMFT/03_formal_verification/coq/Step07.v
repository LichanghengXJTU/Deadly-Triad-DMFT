From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0172_ngq_step07_kernel_span_projection :
  forall (N : nat) (inv_N : R) (Phi : Mat) (c : Vec) (i : nat),
    inv_N * sumN N (fun k => Phi i k * sumN N (fun j => Phi j k * c j))
    = sumN N (fun j => gram_from_Phi N inv_N Phi i j * c j).
Proof.
  intros N inv_N Phi c i.
  assert (HL :
    inv_N * sumN N (fun k => Phi i k * sumN N (fun j => Phi j k * c j))
    = sumN N (fun k => sumN N (fun j => inv_N * (Phi i k * (Phi j k * c j))))).
  { rewrite <- (sumN_scale_l N inv_N
                  (fun k => Phi i k * sumN N (fun j => Phi j k * c j))).
    apply sumN_ext; intros k Hk.
    rewrite <- (sumN_scale_l N (Phi i k)
                  (fun j => Phi j k * c j)).
    rewrite <- (sumN_scale_l N inv_N
                  (fun j => Phi i k * (Phi j k * c j))).
    reflexivity. }
  assert (HR :
    sumN N (fun j => gram_from_Phi N inv_N Phi i j * c j)
    = sumN N (fun j => sumN N (fun k => inv_N * ((Phi i k * Phi j k) * c j)))).
  { apply sumN_ext; intros j Hj.
    unfold gram_from_Phi.
    rewrite <- (sumN_scale_l N inv_N
                  (fun k => Phi i k * Phi j k)).
    rewrite <- (sumN_scale_r N (c j)
                  (fun k => inv_N * (Phi i k * Phi j k))).
    apply sumN_ext; intros k Hk.
    ring. }
  rewrite HL.
  rewrite HR.
  transitivity
    (sumN N (fun k => sumN N (fun j => inv_N * ((Phi i k * Phi j k) * c j)))).
  - apply sumN_ext; intros k Hk.
    apply sumN_ext; intros j Hj.
    ring.
  - symmetry.
    apply sumN_comm.
Qed.
