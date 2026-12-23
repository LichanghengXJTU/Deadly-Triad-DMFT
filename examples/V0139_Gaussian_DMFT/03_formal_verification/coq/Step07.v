From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0139_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim : nat) (Phi : Mat) (c_ker : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_ker t) =
      (inv_sN * inv_sN) *
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_ker t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Sdim Phi c_ker s.
  split.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbn zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - unfold gram_from_Phi.
    assert (Hstep1 :
      sumN Sdim (fun t =>
        ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi t j)) * c_ker t)
      = sumN Sdim (fun t =>
          sumN N (fun j => (inv_sN * inv_sN) * (Phi s j * Phi t j * c_ker t)))).
    { apply sumN_ext. intros t Ht.
      replace (((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi t j)) * c_ker t)
        with ((inv_sN * inv_sN) *
              (sumN N (fun j => Phi s j * Phi t j) * c_ker t)) by ring.
      rewrite <- sumN_scale_r.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hstep1.
    rewrite sumN_comm.
    assert (Hinner : forall j : nat,
      sumN Sdim (fun t => (inv_sN * inv_sN) * (Phi s j * Phi t j * c_ker t))
      = (inv_sN * inv_sN) *
          (Phi s j * sumN Sdim (fun t => Phi t j * c_ker t))).
    { intro j.
      rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c_ker t)).
      rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
                    (fun t => Phi s j * (Phi t j * c_ker t))).
      apply sumN_ext. intros t Ht. ring. }
    transitivity (sumN N (fun j =>
      (inv_sN * inv_sN) *
        (Phi s j * sumN Sdim (fun t => Phi t j * c_ker t)))).
    + apply sumN_ext. intros j Hj. apply Hinner.
    + rewrite sumN_scale_l. reflexivity.
Qed.
