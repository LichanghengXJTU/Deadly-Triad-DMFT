From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0066_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param4)
    (Sdim : nat) (inv_N : R) (Phi : Mat) (s : nat) (c_w_coord : nat -> R),
    inv_sN * inv_sN = inv_N ->
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
     /\
     S_collective_pair B_r
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
     /\
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
       (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
       (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p4_w X) (p4_w Xhat)
              + LUwt * r_wtau N M KB inv_sM (p4_w Xhat) (p4_pi X) (p4_mu X)
              + LUpd * r_piD N M KB inv_sN gamma w_R (p4_w X) (p4_pi Xhat)
              + LUpt * r_pitau M KB inv_sM (p4_pi X) (p4_mu X) (p4_pi Xhat)
              + LUmd * r_muD N M KB inv_sN gamma w_R (p4_w X) (p4_mu Xhat)
              + LUmt * r_mutau M KB inv_sM (p4_pi X) (p4_mu X) (p4_mu Xhat))
       - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p4_w Xhat) (p4_w Xhat)
                  + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p4_pi Xhat) (p4_pi Xhat)
                  + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p4_mu Xhat) (p4_mu Xhat)
                  + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_pi Xhat)
                  + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_mu Xhat)
                  + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p4_pi Xhat) (p4_mu Xhat)))
    /\
    (inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w_coord t))) =
     sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c_w_coord t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Sdim inv_N Phi s c_w_coord Hinv.
  split.
  - exact (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R
      (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
      (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))).
  - unfold gram_from_Phi.
    assert (Hstep1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w_coord t)))
      = inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w_coord t))).
    { rewrite <- (sumN_scale_l N inv_sN
          (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w_coord t))).
      apply sumN_ext; intros j Hj; ring. }
    rewrite Hstep1.
    replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w_coord t))))
      with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w_coord t)))
      by ring.
    rewrite Hinv.
    assert (Hstep2 :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w_coord t))
      = sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w_coord t)))).
    { transitivity (sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c_w_coord t)))).
      - apply sumN_ext; intros j Hj.
        symmetry. apply sumN_scale_l.
      - apply sumN_comm. }
    rewrite Hstep2.
    assert (Hinner : forall t,
      sumN N (fun j => Phi s j * (Phi t j * c_w_coord t))
      = (sumN N (fun j => Phi s j * Phi t j)) * c_w_coord t).
    { intro t.
      transitivity (sumN N (fun j => (Phi s j * Phi t j) * c_w_coord t)).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_r. }
    rewrite <- (sumN_scale_l Sdim inv_N
      (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w_coord t)))).
    apply sumN_ext; intros t Ht.
    rewrite Hinner.
    ring.
Qed.
