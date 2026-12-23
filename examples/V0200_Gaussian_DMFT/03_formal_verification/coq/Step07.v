From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0200_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim : nat) (Phi : Mat) (c : Vec) (inv_phi : R) (t : nat),
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
     S_collective_pair B_r
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
       - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) +
                LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) +
                LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) +
                LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) +
                LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) +
                LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat)) -
       (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) +
                  kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) +
                  kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) +
                  2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) +
                  2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) +
                  2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
    (inv_phi * sumN N (fun j => Phi t j * (inv_phi * sumN Sdim (fun s => Phi s j * c s))) =
     sumN Sdim (fun s => gram_from_Phi N (inv_phi * inv_phi) Phi t s * c s)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Sdim Phi c inv_phi t.
  split.
  - exact (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  - unfold gram_from_Phi.
    assert (Hinner :
      sumN N (fun j => Phi t j * (inv_phi * sumN Sdim (fun s => Phi s j * c s)))
      = inv_phi * sumN N (fun j => Phi t j * sumN Sdim (fun s => Phi s j * c s))).
    { rewrite <- (sumN_scale_l N inv_phi
        (fun j => Phi t j * sumN Sdim (fun s => Phi s j * c s))).
      apply sumN_ext; intros j Hj; ring. }
    rewrite Hinner.
    replace (inv_phi * (inv_phi * sumN N (fun j => Phi t j * sumN Sdim (fun s => Phi s j * c s))))
      with (inv_phi * inv_phi * sumN N (fun j => Phi t j * sumN Sdim (fun s => Phi s j * c s)))
      by ring.
    assert (Hcomm :
      sumN N (fun j => Phi t j * sumN Sdim (fun s => Phi s j * c s))
      = sumN Sdim (fun s => sumN N (fun j => Phi t j * (Phi s j * c s)))).
    { transitivity (sumN N (fun j => sumN Sdim (fun s => Phi t j * (Phi s j * c s)))).
      - apply sumN_ext; intros j Hj.
        symmetry.
        apply sumN_scale_l.
      - apply sumN_comm. }
    rewrite Hcomm.
    assert (Hre :
      sumN Sdim (fun s => sumN N (fun j => Phi t j * (Phi s j * c s)))
      = sumN Sdim (fun s => (sumN N (fun j => Phi t j * Phi s j)) * c s)).
    { apply sumN_ext; intros s Hs.
      rewrite <- (sumN_scale_r N (c s) (fun j => Phi t j * Phi s j)).
      apply sumN_ext; intros j Hj; ring. }
    rewrite Hre.
    rewrite <- (sumN_scale_l Sdim (inv_phi * inv_phi)
      (fun s => (sumN N (fun j => Phi t j * Phi s j)) * c s)).
    apply sumN_ext; intros s Hs; ring.
Qed.
