From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_projection :
  forall (N Sdim : nat) (inv_N : R) (Phi : Mat) (c : Vec) (s : nat),
    (s < Sdim)%nat ->
    sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c t)
    = inv_N * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)).
Proof.
  intros N Sdim inv_N Phi c s Hs.
  unfold gram_from_Phi.
  assert (H1 :
    sumN Sdim (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c t)
    = sumN Sdim (fun t => inv_N * (sumN N (fun j => Phi s j * Phi t j) * c t))).
  { apply sumN_ext. intros t Ht. ring. }
  rewrite H1.
  rewrite sumN_scale_l.
  assert (H2 :
    sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)
    = sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t))).
  { apply sumN_ext. intros t Ht. symmetry. apply sumN_scale_r. }
  rewrite H2.
  rewrite sumN_comm.
  assert (H3 : forall j : nat,
    sumN Sdim (fun t => (Phi s j * Phi t j) * c t)
    = Phi s j * sumN Sdim (fun t => Phi t j * c t)).
  { intros j.
    assert (H3a :
      sumN Sdim (fun t => (Phi s j * Phi t j) * c t)
      = sumN Sdim (fun t => Phi s j * (Phi t j * c t))).
    { apply sumN_ext. intros t Ht. ring. }
    rewrite H3a. apply sumN_scale_l. }
  assert (Hsum :
    sumN N (fun j => sumN Sdim (fun t => (Phi s j * Phi t j) * c t))
    = sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
  { apply sumN_ext. intros j Hj. apply H3. }
  rewrite Hsum.
  reflexivity.
Qed.

Theorem v0264_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw_sc cpi_sc cmu_sc yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (Phi Psi : Mat) (w_R : Vec) (X Xhat : Param4),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    (S_traj_single_exponent cw_sc cpi_sc cmu_sc yD ytau Fw Fpi Fmu OP0 L0
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt))
    /\
    (S_collective_pair B_r OP0 L0 = 0)
    /\
    (forall s : nat, (s < Sdim)%nat ->
       sumN Sdim (fun t => gram_from_Phi N inv_sN Phi s t * p4_w X t)
       = inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * p4_w X t)))
    /\
    (forall s : nat, (s < Sdim)%nat ->
       sumN Sdim (fun t => gram_from_Phi M inv_sM Psi s t * p4_pi X t)
       = inv_sM * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * p4_pi X t)))
    /\
    (forall s : nat, (s < Sdim)%nat ->
       sumN Sdim (fun t => gram_from_Phi M inv_sM Psi s t * p4_mu X t)
       = inv_sM * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * p4_mu X t)))
    /\
    (forall s : nat, (s < Sdim)%nat ->
       sumN Sdim (fun t => gram_from_Phi M inv_sM Psi s t * p4_aux X t)
       = inv_sM * sumN M (fun j => Psi s j * sumN Sdim (fun t => Psi t j * p4_aux X t))).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw_sc cpi_sc cmu_sc
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt Phi Psi w_R X Xhat.
  cbv zeta.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw_sc cpi_sc cmu_sc
    yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R
    (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
    (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair _]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - intros s Hs. exact (step07_kernel_projection N Sdim inv_sN Phi (p4_w X) s Hs).
  - intros s Hs. exact (step07_kernel_projection M Sdim inv_sM Psi (p4_pi X) s Hs).
  - intros s Hs. exact (step07_kernel_projection M Sdim inv_sM Psi (p4_mu X) s Hs).
  - intros s Hs. exact (step07_kernel_projection M Sdim inv_sM Psi (p4_aux X) s Hs).
Qed.
