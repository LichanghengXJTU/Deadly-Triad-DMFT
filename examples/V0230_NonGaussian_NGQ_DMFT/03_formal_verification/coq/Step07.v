From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_v0230_PhiT (Phi : Mat) : Mat := fun a b => Phi b a.

Definition step07_v0230_w (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun i => sumN S_cnt (fun t => inv_sN * (Phi i t * c t)).

Definition step07_v0230_proj (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat) : R :=
  inv_sN * sumN N (fun i => Phi i s * step07_v0230_w N S_cnt inv_sN Phi c i).

Definition step07_v0230_kernel (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat) : R :=
  sumN S_cnt (fun t => gram_from_Phi N (inv_sN * inv_sN) (step07_v0230_PhiT Phi) s t * c t).

Theorem v0230_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_v0230_proj N S_cnt inv_sN Phi c s =
    step07_v0230_kernel N S_cnt inv_sN Phi c s.
Proof.
  intros N S_cnt inv_sN Phi c s.
  unfold step07_v0230_proj, step07_v0230_kernel, step07_v0230_w, step07_v0230_PhiT, gram_from_Phi.
  rewrite <- (sumN_scale_l N inv_sN
    (fun i => Phi i s * sumN S_cnt (fun t => inv_sN * (Phi i t * c t)))).
  transitivity (sumN N
    (fun i =>
      sumN S_cnt
        (fun t => inv_sN * (Phi i s * (inv_sN * (Phi i t * c t)))))).
  - apply sumN_ext; intros i Hi.
    rewrite <- (sumN_scale_l S_cnt (Phi i s)
      (fun t => inv_sN * (Phi i t * c t))).
    rewrite <- (sumN_scale_l S_cnt inv_sN
      (fun t => Phi i s * (inv_sN * (Phi i t * c t)))).
    reflexivity.
  - rewrite (sumN_comm N S_cnt
      (fun i t => inv_sN * (Phi i s * (inv_sN * (Phi i t * c t))))).
    apply sumN_ext; intros t Ht.
    transitivity (sumN N
      (fun i => (inv_sN * inv_sN) * (Phi i s * Phi i t) * c t)).
    + apply sumN_ext; intros i Hi; ring.
    + rewrite (sumN_scale_r N (c t)
        (fun i => (inv_sN * inv_sN) * (Phi i s * Phi i t))).
      rewrite (sumN_scale_l N (inv_sN * inv_sN)
        (fun i => Phi i s * Phi i t)).
      reflexivity.
Qed.
