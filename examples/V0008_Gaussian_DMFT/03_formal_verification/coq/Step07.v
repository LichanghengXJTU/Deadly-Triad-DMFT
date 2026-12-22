From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_v0008_kernel_proj :
  forall (D Sdim : nat) (inv_sD : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sD * sumN D (fun j => Phi s j * (inv_sD * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t => gram_from_Phi D (inv_sD * inv_sD) Phi s t * c t).
Proof.
  intros D Sdim inv_sD Phi c s.
  unfold gram_from_Phi.
  assert (H1 : sumN D (fun j => Phi s j * (inv_sD * sumN Sdim (fun t => Phi t j * c t)))
             = inv_sD * sumN D (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
  { rewrite <- (sumN_scale_l D inv_sD
        (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
    apply sumN_ext; intros j Hj; ring. }
  rewrite H1.
  assert (H2 : sumN D (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
             = sumN D (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext; intros j Hj.
    rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).
    apply sumN_ext; intros t Ht; ring. }
  rewrite H2.
  rewrite (sumN_comm D Sdim (fun j t => Phi s j * (Phi t j * c t))).
  assert (H4 : sumN Sdim (fun t => sumN D (fun j => Phi s j * (Phi t j * c t)))
             = sumN Sdim (fun t => (sumN D (fun j => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext; intros t Ht.
    assert (Hj : sumN D (fun j => Phi s j * (Phi t j * c t))
               = sumN D (fun j => (Phi s j * Phi t j) * c t)).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hj.
    rewrite (sumN_scale_r D (c t) (fun j => Phi s j * Phi t j)).
    reflexivity. }
  rewrite H4.
  replace (inv_sD * (inv_sD * sumN Sdim (fun t => (sumN D (fun j => Phi s j * Phi t j)) * c t)))
    with ((inv_sD * inv_sD) * sumN Sdim (fun t => (sumN D (fun j => Phi s j * Phi t j)) * c t))
    by ring.
  transitivity (sumN Sdim (fun t => (inv_sD * inv_sD) *
      ((sumN D (fun j => Phi s j * Phi t j)) * c t))).
  { symmetry. apply sumN_scale_l. }
  { apply sumN_ext; intros t Ht; ring. }
Qed.

Theorem v0008_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cw_v c_pi_v c_eta_v : Vec),
    (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN Sdim (fun t => Phi t j * cw_v t)))
      = sumN Sdim (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_v t))
    /\ (forall s : nat,
      inv_sM * sumN M (fun j => Psi s j *
        (inv_sM * sumN Sdim (fun t => Psi t j * c_pi_v t)))
      = sumN Sdim (fun t =>
        gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi_v t))
    /\ (forall s : nat,
      1 + inv_sM * sumN M (fun j => Psi s j *
        (inv_sM * sumN Sdim (fun t => Psi t j * c_eta_v t)))
      = 1 + sumN Sdim (fun t =>
        gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_eta_v t))
    /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\ S_collective_pair B_r
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) +
                LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) +
                LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) +
                LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) +
                LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) +
                LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
       - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) +
                    kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) +
                    kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) +
                    2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) +
                    2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) +
                    2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi cw_v c_pi_v c_eta_v.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
    w_R X Xhat) as Heq16.
  cbv zeta in Heq16.
  destruct Heq16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - intros s. exact (step07_v0008_kernel_proj N Sdim inv_sN Phi cw_v s).
  - intros s. exact (step07_v0008_kernel_proj M Sdim inv_sM Psi c_pi_v s).
  - intros s. rewrite (step07_v0008_kernel_proj M Sdim inv_sM Psi c_eta_v s). reflexivity.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
Qed.
