From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0188_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
     yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X4 X4hat : Param4)
    (Phi : Mat) (c_w c_pi c_mu c_eta : Vec),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    let X3 := mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4) in
    let X3hat := mkParam3 (p4_w X4hat) (p4_pi X4hat) (p4_mu X4hat) in
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r OP0 L0 = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X3 X3hat OP0 L0 =
       - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X3) (p_w X3hat) + LUwt * r_wtau N M KB inv_sM (p_w X3hat) (p_pi X3) (p_mu X3)
              + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X3) (p_pi X3hat) + LUpt * r_pitau M KB inv_sM (p_pi X3) (p_mu X3) (p_pi X3hat)
              + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X3) (p_mu X3hat) + LUmt * r_mutau M KB inv_sM (p_pi X3) (p_mu X3) (p_mu X3hat))
       - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w X3hat) (p_w X3hat) + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi X3hat) (p_pi X3hat)
                  + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu X3hat) (p_mu X3hat) + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w X3hat) (p_pi X3hat)
                  + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w X3hat) (p_mu X3hat) + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi X3hat) (p_mu X3hat)) /\
    (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t)))
        = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t) /\
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_pi t)))
        = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_pi t) /\
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_mu t)))
        = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_mu t) /\
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_eta t)))
        = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_eta t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X4 X4hat Phi c_w c_pi c_mu c_eta.
  cbv zeta.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R
    (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
    (mkParam3 (p4_w X4hat) (p4_pi X4hat) (p4_mu X4hat))) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  assert (Hker : forall (c : Vec) (s : nat),
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)).
  {
    intros c s.
    assert (Hstep1 :
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      = (inv_sN * inv_sN) * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
    {
      assert (Hf : sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
                 = sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c t)))).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite Hf.
      rewrite sumN_scale_l.
      assert (Hg : sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
                 = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
      { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
      rewrite Hg.
      rewrite sumN_comm.
      ring.
    }
    assert (Hstep2 :
      sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)
      = (inv_sN * inv_sN) * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
    {
      unfold gram_from_Phi.
      assert (Ht_ext :
        sumN Sdim (fun t => ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi t j)) * c t)
        = sumN Sdim (fun t => (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (Phi t j * c t)))).
      {
        apply sumN_ext. intros t Ht.
        assert (Hrow : (sumN N (fun j => Phi s j * Phi t j)) * c t
                     = sumN N (fun j => Phi s j * (Phi t j * c t))).
        { rewrite <- sumN_scale_r. apply sumN_ext. intros j Hj. ring. }
        rewrite <- Hrow.
        ring.
      }
      rewrite Ht_ext.
      rewrite sumN_scale_l.
      reflexivity.
    }
    transitivity ((inv_sN * inv_sN) * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))));
      [exact Hstep1 | symmetry; exact Hstep2].
  }
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s.
    repeat match goal with |- _ /\ _ => split end.
    + exact (Hker c_w s).
    + exact (Hker c_pi s).
    + exact (Hker c_mu s).
    + exact (Hker c_eta s).
Qed.
