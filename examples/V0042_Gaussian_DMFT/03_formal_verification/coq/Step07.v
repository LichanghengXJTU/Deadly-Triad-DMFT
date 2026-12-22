From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0042_step07_causal_saddle_reduction
  (N M : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3)
  (Phi : Mat) (cw_vec : Vec) :
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\ (forall s : nat,
        inv_sN * sumN N (fun j => Phi s j *
          (inv_sN * sumN N (fun t => Phi t j * cw_vec t)))
        = sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_vec t))
  /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
     = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
  /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
     = - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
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
                  + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)).
Proof.
  destruct
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat)
    as [Htraj [Hpair HAC]].
  repeat split.
  - exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    rewrite <- (sumN_scale_l N inv_sN
      (fun j => Phi s j * (inv_sN * sumN N (fun t => Phi t j * cw_vec t)))).
    assert (Hpt : forall j : nat,
      inv_sN * (Phi s j * (inv_sN * sumN N (fun t => Phi t j * cw_vec t)))
      = inv_sN * inv_sN * sumN N (fun t => Phi s j * Phi t j * cw_vec t)).
    { intros j.
      replace (Phi s j * (inv_sN * sumN N (fun t => Phi t j * cw_vec t)))
        with (inv_sN * (Phi s j * sumN N (fun t => Phi t j * cw_vec t)))
        by ring.
      rewrite <- (sumN_scale_l N (Phi s j)
        (fun t => Phi t j * cw_vec t)).
      replace (sumN N (fun t : nat => Phi s j * (Phi t j * cw_vec t)))
        with (sumN N (fun t : nat => Phi s j * Phi t j * cw_vec t))
        by (apply sumN_ext; intros; ring).
      ring.
    }
    rewrite (sumN_ext N
      (fun j => inv_sN * (Phi s j * (inv_sN * sumN N (fun t => Phi t j * cw_vec t))))
      (fun j => inv_sN * inv_sN * sumN N (fun t => Phi s j * Phi t j * cw_vec t))
      (fun j _ => Hpt j)).
    rewrite sumN_scale_l.
    rewrite (sumN_comm N N (fun j t => Phi s j * Phi t j * cw_vec t)).
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros t Ht.
    rewrite (sumN_scale_r N (cw_vec t) (fun j => Phi s j * Phi t j)).
    ring.
  - exact Htraj.
  - exact HAC.
Qed.
