From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_gram_projection :
  forall (N Sdim : nat) (Phi : Mat) (c_w : Vec) (inv_sNk : R) (s : nat),
    inv_sNk * dot N (fun j => Phi s j)
      (fun j => inv_sNk * sumN Sdim (fun t => Phi t j * c_w t))
    = sumN Sdim (fun t => gram_from_Phi N (inv_sNk * inv_sNk) Phi s t * c_w t).
Proof.
  intros N Sdim Phi c_w inv_sNk s.
  unfold dot, gram_from_Phi.
  cbn beta.
  assert (H1 :
    sumN N (fun j => Phi s j * (inv_sNk * sumN Sdim (fun t => Phi t j * c_w t)))
    = sumN N (fun j => inv_sNk * (Phi s j * sumN Sdim (fun t => Phi t j * c_w t)))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite H1.
  rewrite sumN_scale_l.
  replace (inv_sNk * (inv_sNk * sumN N
            (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w t))))
    with ((inv_sNk * inv_sNk) * sumN N
            (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w t))) by ring.
  set (Y := sumN N
    (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w t))).
  assert (HY : Y = sumN Sdim
      (fun t => sumN N (fun j => Phi s j * Phi t j) * c_w t)).
  { unfold Y.
    assert (H2 :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w t))
      = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c_w t)))).
    { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
    rewrite H2.
    rewrite sumN_comm.
    apply sumN_ext. intros t Ht.
    assert (H3 :
      sumN N (fun j => Phi s j * (Phi t j * c_w t))
      = sumN N (fun j => (Phi s j * Phi t j) * c_w t)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite H3.
    apply sumN_scale_r.
  }
  rewrite HY.
  rewrite <- sumN_scale_l.
  apply sumN_ext. intros t Ht.
  ring.
Qed.

Theorem v0137_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec) (inv_sNk : R),
  (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt)) /\
  (S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
  (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - B_r *
        (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
         + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
         + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
         + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
         + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
         + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) *
        (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
         + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
         + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
         + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
         + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (forall s : nat,
      inv_sNk * dot N (fun j => Phi s j)
        (fun j => inv_sNk * sumN Sdim (fun t => Phi t j * c_w t))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sNk * inv_sNk) Phi s t * c_w t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
    yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w inv_sNk.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
      yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  simpl in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s. apply step07_gram_projection.
Qed.
