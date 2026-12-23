From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_projection :
  forall (D K : nat) (inv_s : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_s * sumN K (fun j => Phi s j * (inv_s * sumN D (fun t => Phi t j * c t)))
    = sumN D (fun t => gram_from_Phi K (inv_s * inv_s) Phi s t * c t).
Proof.
  intros D K inv_s Phi c s.
  assert (Hinside :
    sumN K (fun j => Phi s j * (inv_s * sumN D (fun t => Phi t j * c t)))
    = inv_s * sumN K (fun j => sumN D (fun t => Phi s j * (Phi t j * c t)))).
  { rewrite <- (sumN_scale_l K inv_s
        (fun j => sumN D (fun t => Phi s j * (Phi t j * c t)))).
    apply sumN_ext. intros j Hj.
    rewrite (sumN_scale_l D (Phi s j) (fun t => Phi t j * c t)).
    ring. }
  transitivity ((inv_s * inv_s) *
    sumN K (fun j => sumN D (fun t => Phi s j * (Phi t j * c t)))).
  { rewrite Hinside. ring. }
  assert (Hsplit :
    sumN D (fun t => sumN K (fun j => Phi s j * (Phi t j * c t)))
    = sumN D (fun t => (sumN K (fun j => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext. intros t Ht.
    rewrite <- (sumN_scale_r K (c t) (fun j => Phi s j * Phi t j)).
    apply sumN_ext. intros j Hj.
    ring. }
  rewrite (sumN_comm K D (fun j t => Phi s j * (Phi t j * c t))).
  rewrite Hsplit.
  unfold gram_from_Phi.
  rewrite <- (sumN_scale_l D (inv_s * inv_s)
    (fun t => (sumN K (fun j => Phi s j * Phi t j)) * c t)).
  apply sumN_ext. intros t Ht.
  ring.
Qed.

Theorem v0237_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cw_feat cpi_feat cmu_feat ceta_feat : Vec),
    (let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
     let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
     S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
       - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
     S_collective_pair B_r OP0 L0 = 0 /\
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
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
                  + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\ (forall s : nat,
          inv_sN * sumN N (fun j => Phi s j *
            (inv_sN * sumN Sdim (fun t => Phi t j * cw_feat t)))
          = sumN Sdim (fun t =>
              gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_feat t))
    /\ (forall s : nat,
          inv_sM * sumN M (fun j => Psi s j *
            (inv_sM * sumN Sdim (fun t => Psi t j * cpi_feat t)))
          = sumN Sdim (fun t =>
              gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpi_feat t))
    /\ (forall s : nat,
          inv_sM * sumN M (fun j => Psi s j *
            (inv_sM * sumN Sdim (fun t => Psi t j * cmu_feat t)))
          = sumN Sdim (fun t =>
              gram_from_Phi M (inv_sM * inv_sM) Psi s t * cmu_feat t))
    /\ (forall s : nat,
          inv_sM * sumN M (fun j => Psi s j *
            (inv_sM * sumN Sdim (fun t => Psi t j * ceta_feat t)))
          = sumN Sdim (fun t =>
              gram_from_Phi M (inv_sM * inv_sM) Psi s t * ceta_feat t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Psi cw_feat cpi_feat cmu_feat ceta_feat.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq16_causal_saddle_traj_and_susceptibility_reduction
             N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
             yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
             LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  - intros s.
    exact (step07_kernel_projection Sdim N inv_sN Phi cw_feat s).
  - intros s.
    exact (step07_kernel_projection Sdim M inv_sM Psi cpi_feat s).
  - intros s.
    exact (step07_kernel_projection Sdim M inv_sM Psi cmu_feat s).
  - intros s.
    exact (step07_kernel_projection Sdim M inv_sM Psi ceta_feat s).
Qed.
