From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_feature_w (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN S (fun t : nat => Phi t j * c t).

Definition Step07_kernel_proj (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat) : R :=
  inv_sN * sumN N (fun j : nat => Phi s j * Step07_feature_w S N inv_sN Phi c j).

Definition Step07_kernel_apply (S : nat) (K : Mat) (c : Vec) (s : nat) : R :=
  sumN S (fun t : nat => K s t * c t).

Lemma Step07_kernel_projection_identity :
  forall (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    Step07_kernel_proj S N inv_sN Phi c s =
    Step07_kernel_apply S (gram_from_Phi N (inv_sN * inv_sN) Phi) c s.
Proof.
  intros S N inv_sN Phi c s.
  unfold Step07_kernel_proj, Step07_feature_w, Step07_kernel_apply, gram_from_Phi.
  transitivity
    (sumN N (fun j : nat =>
      sumN S (fun t : nat =>
        inv_sN * inv_sN * Phi s j * Phi t j * c t))).
  - rewrite <- (sumN_scale_l N inv_sN
        (fun j : nat =>
          Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t)))).
    apply sumN_ext.
    intros j Hj.
    assert (Hsum :
      sumN S (fun t : nat =>
        inv_sN * inv_sN * Phi s j * Phi t j * c t)
      = (inv_sN * inv_sN * Phi s j) *
        sumN S (fun t : nat => Phi t j * c t)).
    { rewrite <- (sumN_scale_l S (inv_sN * inv_sN * Phi s j)
          (fun t : nat => Phi t j * c t)).
      apply sumN_ext.
      intros t Ht.
      ring. }
    rewrite Hsum.
    ring.
  - rewrite (sumN_comm N S
      (fun (j t : nat) =>
        inv_sN * inv_sN * Phi s j * Phi t j * c t)).
    apply sumN_ext.
    intros t Ht.
    assert (HsumN :
      sumN N (fun j : nat =>
        inv_sN * inv_sN * Phi s j * Phi t j * c t)
      = (inv_sN * inv_sN * c t) *
        sumN N (fun j : nat => Phi s j * Phi t j)).
    { rewrite <- (sumN_scale_l N (inv_sN * inv_sN * c t)
          (fun j : nat => Phi s j * Phi t j)).
      apply sumN_ext.
      intros j Hj.
      ring. }
    rewrite HsumN.
    ring.
Qed.

Theorem v0212_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (inv_k : R),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    (forall s : nat,
      Step07_kernel_proj S N inv_k Phi c s =
      Step07_kernel_apply S (gram_from_Phi N (inv_k * inv_k) Phi) c s).
Proof.
  intros N M S KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
    yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c inv_k.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
      yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - intros s. apply Step07_kernel_projection_identity.
Qed.
