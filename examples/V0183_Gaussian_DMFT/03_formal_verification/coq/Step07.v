From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0183_step07_causal_saddle_reduction :
  forall (S_dim N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi : Mat) (cw_vec : Vec) (inv_sN_kernel : R),
  ((S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) /\
   (S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
   (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
              + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
              + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
              + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
              + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
              + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                 + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                 + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                 + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))) /\
  (forall (s : nat), (s < S_dim)%nat ->
      inv_sN_kernel * sumN N (fun j : nat =>
        Phi s j * (inv_sN_kernel * sumN S_dim (fun t : nat => Phi t j * cw_vec t))) =
      sumN S_dim (fun t : nat =>
        gram_from_Phi N (inv_sN_kernel * inv_sN_kernel) Phi s t * cw_vec t)).
Proof.
  intros S_dim N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cw_vec inv_sN_kernel.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair Hac]].
  split.
  - split.
    + exact Htraj.
    + split.
      * exact Hpair.
      * exact Hac.
  - intros s Hs.
    assert (Hinner :
      sumN N (fun j : nat => Phi s j * (inv_sN_kernel * sumN S_dim (fun t : nat => Phi t j * cw_vec t)))
      = inv_sN_kernel * sumN N (fun j : nat => Phi s j * sumN S_dim (fun t : nat => Phi t j * cw_vec t))).
    { rewrite <- (sumN_scale_l N inv_sN_kernel
        (fun j : nat => Phi s j * sumN S_dim (fun t : nat => Phi t j * cw_vec t))).
      apply sumN_ext; intros j Hj; ring. }
    assert (H1 :
      inv_sN_kernel * sumN N (fun j : nat => Phi s j * (inv_sN_kernel * sumN S_dim (fun t : nat => Phi t j * cw_vec t)))
      = (inv_sN_kernel * inv_sN_kernel) * sumN N (fun j : nat => Phi s j * sumN S_dim (fun t : nat => Phi t j * cw_vec t))).
    { rewrite Hinner. ring. }
    assert (HA :
      sumN N (fun j : nat => Phi s j * sumN S_dim (fun t : nat => Phi t j * cw_vec t))
      = sumN S_dim (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * cw_vec t)).
    { assert (Hswap :
        sumN N (fun j : nat => Phi s j * sumN S_dim (fun t : nat => Phi t j * cw_vec t))
        = sumN N (fun j : nat => sumN S_dim (fun t : nat => Phi s j * (Phi t j * cw_vec t)))).
      { apply sumN_ext; intros j Hj. symmetry. apply sumN_scale_l. }
      rewrite Hswap.
      rewrite sumN_comm.
      apply sumN_ext; intros t Ht.
      rewrite <- (sumN_scale_r N (cw_vec t) (fun j : nat => Phi s j * Phi t j)).
      apply sumN_ext; intros j Hj; ring. }
    rewrite H1, HA.
    unfold gram_from_Phi.
    rewrite <- (sumN_scale_l S_dim (inv_sN_kernel * inv_sN_kernel)
      (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * cw_vec t)).
    apply sumN_ext; intros t Ht; ring.
Qed.
