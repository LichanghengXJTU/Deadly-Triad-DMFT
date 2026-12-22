From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_gram_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c w : Vec),
    (forall j, w j = inv_sN * sumN Sdim (fun t => Phi t j * c t)) ->
    forall s,
      inv_sN * sumN N (fun j => Phi s j * w j) =
      sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N Sdim inv_sN Phi c w Hw s.
  assert (H1 : sumN N (fun j => Phi s j * w j) =
               sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. rewrite (Hw j). ring. }
  rewrite H1.
  rewrite sumN_scale_l.
  assert (H2 :
    sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) =
    sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
  { assert (Hmid :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) =
      sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
    { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
    rewrite Hmid. apply sumN_comm. }
  rewrite H2.
  replace (inv_sN * (inv_sN * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))))
    with ((inv_sN * inv_sN) * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))))
    by ring.
  rewrite <- sumN_scale_l.
  apply sumN_ext. intros t Ht.
  unfold gram_from_Phi.
  assert (Hinner :
    sumN N (fun j => Phi s j * (Phi t j * c t)) =
    (sumN N (fun j => Phi s j * Phi t j)) * c t).
  { assert (Hmid :
      sumN N (fun j => Phi s j * (Phi t j * c t)) =
      sumN N (fun j => (Phi s j * Phi t j) * c t)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hmid. apply sumN_scale_r. }
  rewrite Hinner. ring.
Qed.

Theorem v0132_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim : nat) (Phi Psi : Mat)
    (c_w c_pi c_eta w_phi th_pi eta_vec : Vec),
    (forall j, w_phi j = inv_sN * sumN Sdim (fun s => Phi s j * c_w s)) ->
    (forall j, th_pi j = inv_sM * sumN Sdim (fun s => Psi s j * c_pi s)) ->
    (forall j, eta_vec j = inv_sM * sumN Sdim (fun s => Psi s j * c_eta s)) ->
    S_traj_single_exponent cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
             + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
             + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
             + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) *
        (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
         + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
         + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
         + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
         + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall s, inv_sN * sumN N (fun j => Phi s j * w_phi j) =
      sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)) /\
    (forall s, inv_sM * sumN M (fun j => Psi s j * th_pi j) =
      sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi t)) /\
    (forall s, inv_sM * sumN M (fun j => Psi s j * eta_vec j) =
      sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_eta t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Sdim Phi Psi c_w c_pi c_eta w_phi th_pi eta_vec Hw Hth Heta.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
              N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw_s cpi_s cmu_s yD ytau Fw Fpi Fmu
              Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
              LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s. exact (Step07_gram_projection N Sdim inv_sN Phi c_w w_phi Hw s).
  - intros s. exact (Step07_gram_projection M Sdim inv_sM Psi c_pi th_pi Hth s).
  - intros s. exact (Step07_gram_projection M Sdim inv_sM Psi c_eta eta_vec Heta s).
Qed.
