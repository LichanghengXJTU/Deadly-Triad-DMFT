From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_embed (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN S (fun s => Phi s j * c s).

Definition step07_project (S N : nat) (inv_sN : R) (Phi : Mat) (v : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * v j).

Definition step07_gram_apply (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Lemma step07_kernel_projection_pointwise :
  forall (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_project S N inv_sN Phi (step07_embed S N inv_sN Phi c) s =
    step07_gram_apply S N inv_sN Phi c s.
Proof.
  intros S N inv_sN Phi c s.
  unfold step07_project, step07_embed, step07_gram_apply, gram_from_Phi.
  replace (sumN N (fun j : nat =>
             Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t))))
    with (sumN N (fun j : nat =>
             inv_sN * (Phi s j * sumN S (fun t : nat => Phi t j * c t))))
    by (apply sumN_ext; intros j Hj; ring).
  rewrite sumN_scale_l.
  replace (sumN N (fun j : nat =>
             Phi s j * sumN S (fun t : nat => Phi t j * c t)))
    with (sumN N (fun j : nat =>
             sumN S (fun t : nat => Phi s j * (Phi t j * c t))))
    by (apply sumN_ext; intros j Hj; rewrite <- sumN_scale_l; reflexivity).
  rewrite sumN_comm.
  replace (sumN S (fun t : nat =>
             sumN N (fun j : nat => Phi s j * (Phi t j * c t))))
    with (sumN S (fun t : nat =>
             sumN N (fun j : nat => Phi s j * Phi t j) * c t))
    by (apply sumN_ext; intros t Ht;
        replace (sumN N (fun j : nat => Phi s j * (Phi t j * c t)))
          with (sumN N (fun j : nat => (Phi s j * Phi t j) * c t))
          by (apply sumN_ext; intros j Hj; ring);
        rewrite sumN_scale_r; reflexivity).
  transitivity ((inv_sN * inv_sN) *
    sumN S (fun t : nat =>
      sumN N (fun j : nat => Phi s j * Phi t j) * c t)).
  { ring. }
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros t Ht.
  ring.
Qed.

Theorem v0175_step07_causal_saddle_reduction :
  forall (N M Sk Nk : nat)
         (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu
          cw_scalar cpi_scalar cmu_scalar
          yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi : Mat) (c_kern : Vec) (inv_k : R),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_traj_single_exponent cw_scalar cpi_scalar cmu_scalar yD ytau Fw Fpi Fmu OP0 L0 =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r OP0 L0 = 0 /\
    (forall s : nat,
       step07_project Sk Nk inv_k Phi
         (step07_embed Sk Nk inv_k Phi c_kern) s =
       step07_gram_apply Sk Nk inv_k Phi c_kern s).
Proof.
  intros N M Sk Nk KB B_r inv_sN inv_sM gamma kw kpi kmu
         cw_scalar cpi_scalar cmu_scalar yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_kern inv_k.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu
       cw_scalar cpi_scalar cmu_scalar yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  cbv zeta.
  split.
  { exact Htraj. }
  split.
  { exact Hpair. }
  { intros s. apply step07_kernel_projection_pointwise. }
Qed.
