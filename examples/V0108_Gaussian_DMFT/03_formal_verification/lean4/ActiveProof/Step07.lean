import DMFTFoundations

noncomputable section

namespace V0108Cert

open DMFTFoundations

theorem v0108_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (invPhi : ℝ) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w +
              LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
              LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi +
              LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
              LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu +
              LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
      (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w +
                 kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
                 kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu +
                 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
                 2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu +
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
    (∀ s, s < N →
      invPhi * sumN N (fun j => Phi s j * (invPhi * sumN N (fun t => Phi t j * c t))) =
      sumN N (fun t => gram_from_Phi N (invPhi ^ 2) Phi s t * c t)) := by
  have hMain := eq16_causal_saddle_traj_and_susceptibility_reduction N M KB
    B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  refine And.intro hMain.1 (And.intro hMain.2.1 (And.intro hMain.2.2 ?_))
  intro s hs
  calc
    invPhi * sumN N (fun j => Phi s j * (invPhi * sumN N (fun t => Phi t j * c t)))
        = invPhi * sumN N (fun j => invPhi * (Phi s j * sumN N (fun t => Phi t j * c t))) := by
            congr 1
            apply sumN_ext
            intro j hj
            ring
    _ = invPhi * (invPhi * sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * c t))) := by
            rw [sumN_scale_l]
    _ = invPhi * (invPhi * sumN N (fun j => sumN N (fun t => Phi s j * (Phi t j * c t)))) := by
            congr 1
            congr 1
            apply sumN_ext
            intro j hj
            exact (sumN_scale_l N (Phi s j) (fun t => Phi t j * c t)).symm
    _ = invPhi * (invPhi * sumN N (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))) := by
            congr 1
            congr 1
            exact sumN_comm N N (fun j t => Phi s j * (Phi t j * c t))
    _ = invPhi * (invPhi * sumN N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
            congr 1
            congr 1
            apply sumN_ext
            intro t ht
            calc
              sumN N (fun j => Phi s j * (Phi t j * c t))
                  = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
                      apply sumN_ext
                      intro j hj
                      ring
              _ = sumN N (fun j => Phi s j * Phi t j) * c t := by
                      rw [sumN_scale_r]
    _ = sumN N (fun t => gram_from_Phi N (invPhi ^ 2) Phi s t * c t) := by
            dsimp [gram_from_Phi]
            calc
              invPhi * (invPhi * sumN N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t))
                  = invPhi ^ 2 * sumN N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
                      ring
              _ = sumN N (fun t => invPhi ^ 2 * ((sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
                      rw [← sumN_scale_l]
              _ = sumN N (fun t => (invPhi ^ 2 * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
                      apply sumN_ext
                      intro t ht
                      ring

end V0108Cert
