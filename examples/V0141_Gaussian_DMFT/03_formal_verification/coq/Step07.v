From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0141_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (scaleN scaleM : R)
    (c_w c_pi c_mu : Vec) (b_mu eta_mu : R),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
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
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall s : nat,
      scaleN * sumN N (fun j => Phi s j * (scaleN * sumN Sdim (fun t => Phi t j * c_w t))) =
      sumN Sdim (fun t => gram_from_Phi N (scaleN * scaleN) Phi s t * c_w t)) /\
    (forall s : nat,
      scaleM * sumN M (fun j => Psi s j * (scaleM * sumN Sdim (fun t => Psi t j * c_pi t))) =
      sumN Sdim (fun t => gram_from_Phi M (scaleM * scaleM) Psi s t * c_pi t)) /\
    (forall (n s : nat),
      (1 - eta_mu) ^ n * b_mu
        + scaleM * sumN M (fun j => Psi s j * (scaleM * sumN Sdim (fun t => Psi t j * c_mu t))) =
      (1 - eta_mu) ^ n * b_mu
        + sumN Sdim (fun t => gram_from_Phi M (scaleM * scaleM) Psi s t * c_mu t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu.
  intros Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt.
  intros w_R X Xhat Phi Psi scaleN scaleM c_w c_pi c_mu b_mu eta_mu.
  cbv zeta.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
      w_R X Xhat) as Heq16.
  cbv zeta in Heq16.
  destruct Heq16 as [Htraj [Hpair Hsac]].

  assert
    (Hproj :
      forall (Kdim Fdim : nat) (P : Mat) (c : Vec) (sc : R) (s : nat),
        sc * sumN Kdim (fun j => P s j * (sc * sumN Fdim (fun t => P t j * c t))) =
        sumN Fdim (fun t => gram_from_Phi Kdim (sc * sc) P s t * c t)).
  { intros Kdim Fdim P c sc s.
    unfold gram_from_Phi.
    assert
      (Hstep1 :
        sumN Kdim (fun j => P s j * (sc * sumN Fdim (fun t => P t j * c t))) =
        sumN Kdim (fun j => sc * (P s j * sumN Fdim (fun t => P t j * c t)))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hstep1.
    rewrite sumN_scale_l.
    assert
      (Hext :
        sumN Kdim (fun j => P s j * sumN Fdim (fun t => P t j * c t)) =
        sumN Kdim (fun j => sumN Fdim (fun t => P s j * (P t j * c t)))).
    { apply sumN_ext. intros j Hj.
      rewrite <- (sumN_scale_l Fdim (P s j) (fun t => P t j * c t)).
      reflexivity. }
    rewrite Hext.
    rewrite sumN_comm.
    assert
      (Hinner :
        forall t : nat,
          sumN Kdim (fun j => P s j * (P t j * c t)) =
          (sumN Kdim (fun j => P s j * P t j)) * c t).
    { intros t.
      assert
        (Hr :
          sumN Kdim (fun j => P s j * (P t j * c t)) =
          sumN Kdim (fun j => (P s j * P t j) * c t)).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite Hr.
      apply sumN_scale_r. }
    assert
      (Houter :
        sumN Fdim (fun t => sumN Kdim (fun j => P s j * (P t j * c t))) =
        sumN Fdim (fun t => (sumN Kdim (fun j => P s j * P t j)) * c t)).
    { apply sumN_ext. intros t Ht. exact (Hinner t). }
    rewrite Houter.
    replace
      (sc * (sc * sumN Fdim (fun t => (sumN Kdim (fun j => P s j * P t j)) * c t)))
      with
      ((sc * sc) * sumN Fdim (fun t => (sumN Kdim (fun j => P s j * P t j)) * c t)) by ring.
    rewrite <- (sumN_scale_l Fdim (sc * sc)
      (fun t => (sumN Kdim (fun j => P s j * P t j)) * c t)).
    apply sumN_ext. intros t Ht. ring. }

  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact Hsac.
  - exact (Hproj N Sdim Phi c_w scaleN).
  - exact (Hproj M Sdim Psi c_pi scaleM).
  - intros n s.
    rewrite (Hproj M Sdim Psi c_mu scaleM s).
    reflexivity.
Qed.
