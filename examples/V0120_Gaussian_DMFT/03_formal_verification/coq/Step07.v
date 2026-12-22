From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0120_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (inv_K : R) (Sdim : nat) (PhiK : Mat) (cK : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      inv_K * sumN N (fun i => PhiK s i * (inv_K * sumN Sdim (fun t => PhiK t i * cK t))) =
      sumN Sdim (fun t => gram_from_Phi N (inv_K * inv_K) PhiK s t * cK t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat inv_K Sdim PhiK cK.
  split.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H.
    cbv zeta in H.
    exact (proj1 (proj2 H)).
  - intros s.
    assert (H1 :
      sumN N (fun i => PhiK s i * (inv_K * sumN Sdim (fun t => PhiK t i * cK t)))
      = inv_K * sumN N (fun i => PhiK s i * sumN Sdim (fun t => PhiK t i * cK t))).
    { rewrite <- (sumN_scale_l N inv_K
          (fun i => PhiK s i * sumN Sdim (fun t => PhiK t i * cK t))).
      apply sumN_ext; intros i Hi; ring. }
    assert (H2 :
      sumN N (fun i => PhiK s i * sumN Sdim (fun t => PhiK t i * cK t))
      = sumN N (fun i => sumN Sdim (fun t => (PhiK s i * PhiK t i) * cK t))).
    { apply sumN_ext; intros i Hi.
      rewrite <- (sumN_scale_l Sdim (PhiK s i) (fun t => PhiK t i * cK t)).
      apply sumN_ext; intros t Ht; ring. }
    assert (H3 :
      sumN N (fun i => sumN Sdim (fun t => (PhiK s i * PhiK t i) * cK t))
      = sumN Sdim (fun t => sumN N (fun i => (PhiK s i * PhiK t i) * cK t))).
    { exact (sumN_comm N Sdim (fun i t => (PhiK s i * PhiK t i) * cK t)). }
    assert (H4 :
      sumN Sdim (fun t => sumN N (fun i => (PhiK s i * PhiK t i) * cK t))
      = sumN Sdim (fun t => (sumN N (fun i => PhiK s i * PhiK t i)) * cK t)).
    { apply sumN_ext; intros t Ht.
      exact (sumN_scale_r N (cK t) (fun i => PhiK s i * PhiK t i)). }
    unfold gram_from_Phi.
    rewrite H1.
    replace (inv_K * (inv_K * sumN N (fun i => PhiK s i * sumN Sdim (fun t => PhiK t i * cK t))))
      with ((inv_K * inv_K) * sumN N (fun i => PhiK s i * sumN Sdim (fun t => PhiK t i * cK t)))
      by ring.
    rewrite H2.
    rewrite H3.
    rewrite H4.
    rewrite <- (sumN_scale_l Sdim (inv_K * inv_K)
                  (fun t => (sumN N (fun i => PhiK s i * PhiK t i)) * cK t)).
    apply sumN_ext; intros t Ht; ring.
Qed.
