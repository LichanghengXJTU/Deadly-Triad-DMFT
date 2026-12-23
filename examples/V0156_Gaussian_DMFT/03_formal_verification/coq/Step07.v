From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution
  Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_v0156_kernel_projection :
  forall (Sdim N : nat) (inv_s : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_s * sumN N (fun j =>
      Phi s j * (inv_s * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t =>
        gram_from_Phi N (inv_s * inv_s) Phi s t * c t).
Proof.
  intros Sdim N inv_s Phi c s.
  unfold gram_from_Phi.
  assert (Hinner2 : forall j,
      Phi s j * (inv_s * sumN Sdim (fun t => Phi t j * c t))
      = sumN Sdim (fun t => (inv_s * Phi s j * Phi t j) * c t)).
  {
    intros j.
    replace (Phi s j * (inv_s * sumN Sdim (fun t => Phi t j * c t)))
      with ((Phi s j * inv_s) * sumN Sdim (fun t => Phi t j * c t))
      by ring.
    rewrite <- (sumN_scale_l Sdim (Phi s j * inv_s)
      (fun t => Phi t j * c t)).
    apply sumN_ext; intros t Ht; ring.
  }
  assert (Hsum2 :
      sumN N (fun j =>
          Phi s j * (inv_s * sumN Sdim (fun t => Phi t j * c t)))
      = sumN N (fun j =>
          sumN Sdim (fun t => (inv_s * Phi s j * Phi t j) * c t))).
  { apply sumN_ext; intros j Hj; apply Hinner2. }
  rewrite Hsum2.
  rewrite (sumN_comm N Sdim
    (fun j t => (inv_s * Phi s j * Phi t j) * c t)).
  rewrite <- (sumN_scale_l Sdim inv_s
    (fun t => sumN N (fun j => (inv_s * Phi s j * Phi t j) * c t))).
  apply sumN_ext; intros t Ht.
  rewrite (sumN_scale_r N (c t) (fun j => inv_s * Phi s j * Phi t j)).
  assert (Hassoc :
      sumN N (fun j => inv_s * Phi s j * Phi t j)
      = sumN N (fun j => inv_s * (Phi s j * Phi t j))).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite Hassoc.
  rewrite (sumN_scale_l N inv_s (fun j => Phi s j * Phi t j)).
  ring.
Qed.

Theorem v0156_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cwv cpiv cmuv : Vec) (inv_SN inv_SM : R),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ (forall s,
          inv_SN * sumN N (fun j =>
            Phi s j * (inv_SN * sumN Sdim (fun t => Phi t j * cwv t)))
          = sumN Sdim (fun t =>
              gram_from_Phi N (inv_SN * inv_SN) Phi s t * cwv t))
    /\ (forall s,
          inv_SM * sumN M (fun j =>
            Psi s j * (inv_SM * sumN Sdim (fun t => Psi t j * cpiv t)))
          = sumN Sdim (fun t =>
              gram_from_Phi M (inv_SM * inv_SM) Psi s t * cpiv t))
    /\ (forall s,
          inv_SM * sumN M (fun j =>
            Psi s j * (inv_SM * sumN Sdim (fun t => Psi t j * cmuv t)))
          = sumN Sdim (fun t =>
              gram_from_Phi M (inv_SM * inv_SM) Psi s t * cmuv t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Psi cwv cpiv cmuv inv_SN inv_SM.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
        yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [Htraj [Hpair HAC]].
    exact Hpair.
  - intro s.
    exact (Step07_v0156_kernel_projection Sdim N inv_SN Phi cwv s).
  - intro s.
    exact (Step07_v0156_kernel_projection Sdim M inv_SM Psi cpiv s).
  - intro s.
    exact (Step07_v0156_kernel_projection Sdim M inv_SM Psi cmuv s).
Qed.
