From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0263_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (i : nat),
    inv_sN * sumN N
      (fun k => Phi i k * (inv_sN * sumN S_cnt (fun s => Phi s k * c s)))
    = sumN S_cnt
      (fun s => gram_from_Phi N (inv_sN * inv_sN) Phi i s * c s).
Proof.
  intros N S_cnt inv_sN Phi c i.
  unfold gram_from_Phi.
  rewrite <- (sumN_scale_l N inv_sN
    (fun k => Phi i k * (inv_sN * sumN S_cnt (fun s => Phi s k * c s)))).
  transitivity
    (sumN N (fun k =>
       sumN S_cnt (fun s =>
         inv_sN * (Phi i k * (inv_sN * (Phi s k * c s)))))).
  { apply sumN_ext; intros k Hk.
    rewrite <- (sumN_scale_l S_cnt inv_sN
      (fun s => Phi s k * c s)).
    rewrite <- (sumN_scale_l S_cnt (Phi i k)
      (fun s => inv_sN * (Phi s k * c s))).
    rewrite <- (sumN_scale_l S_cnt inv_sN
      (fun s => Phi i k * (inv_sN * (Phi s k * c s)))).
    reflexivity. }
  rewrite sumN_comm.
  apply sumN_ext; intros s Hs.
  transitivity
    ((inv_sN * inv_sN) *
       sumN N (fun k => (Phi i k * Phi s k) * c s)).
  { rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
       (fun k => (Phi i k * Phi s k) * c s)).
    apply sumN_ext; intros k Hk.
    ring. }
  { rewrite sumN_scale_r.
    ring. }
Qed.
