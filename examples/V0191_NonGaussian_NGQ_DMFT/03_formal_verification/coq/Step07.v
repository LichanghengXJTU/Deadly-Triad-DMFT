From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Theorem v0191_ngq_step07_kernel_span_projection :
  forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c_w : Vec) (i : nat),
    sumN S_cnt (fun j : nat => gram_from_Phi N (inv_sN * inv_sN) Phi i j * c_w j)
    =
    sumN N (fun s : nat =>
      (inv_sN * Phi i s) *
      sumN S_cnt (fun j : nat => (inv_sN * Phi j s) * c_w j)).
Proof.
  intros N S_cnt inv_sN Phi c_w i.
  unfold gram_from_Phi.
  transitivity
    (sumN S_cnt
      (fun j : nat =>
        sumN N
          (fun s : nat =>
            (inv_sN * inv_sN) * (Phi i s * Phi j s) * c_w j))).
  - apply sumN_ext; intros j Hj.
    symmetry.
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN) (fun s : nat => Phi i s * Phi j s)).
    rewrite (sumN_scale_r N (c_w j) (fun s : nat => (inv_sN * inv_sN) * (Phi i s * Phi j s))).
    reflexivity.
  - rewrite (sumN_comm S_cnt N
      (fun (j s : nat) => (inv_sN * inv_sN) * (Phi i s * Phi j s) * c_w j)).
    apply sumN_ext; intros s Hs.
    transitivity
      (sumN S_cnt
        (fun j : nat =>
          (inv_sN * Phi i s) * ((inv_sN * Phi j s) * c_w j))).
    + apply sumN_ext; intros j Hj.
      ring.
    + apply (sumN_scale_l S_cnt (inv_sN * Phi i s)
        (fun j : nat => (inv_sN * Phi j s) * c_w j)).
Qed.
