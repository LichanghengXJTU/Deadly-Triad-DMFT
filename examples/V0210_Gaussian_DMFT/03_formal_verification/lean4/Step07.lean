import DMFTFoundations

noncomputable section

namespace V0210Cert

open DMFTFoundations

theorem v0210_step07_causal_saddle_reduction
    (N M S_feat : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (c_kern : Vec) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
      S_collective_pair B_r OP0 L0 = 0 ∧
      S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
        -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w + LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
                LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi + LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
                LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu + LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
          (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
                     kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
                     2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu + 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
      (∀ s, s < S_feat →
        inv_sN * dot N (fun j => Phi s j)
            (fun j => inv_sN * sumN S_feat (fun t => Phi t j * c_kern t)) =
          dot S_feat (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t) c_kern) := by
  have hEq := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt
    w_R X Xhat
  have hK : ∀ s, s < S_feat →
      inv_sN * dot N (fun j => Phi s j)
          (fun j => inv_sN * sumN S_feat (fun t => Phi t j * c_kern t)) =
        dot S_feat (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t) c_kern := by
    intro s _
    unfold dot gram_from_Phi
    have hpull1 :
        sumN N (fun j => Phi s j * (inv_sN * sumN S_feat (fun t => Phi t j * c_kern t)))
          = inv_sN * sumN N (fun j => Phi s j * sumN S_feat (fun t => Phi t j * c_kern t)) := by
      calc
        sumN N (fun j => Phi s j * (inv_sN * sumN S_feat (fun t => Phi t j * c_kern t)))
            = sumN N (fun j => inv_sN * (Phi s j * sumN S_feat (fun t => Phi t j * c_kern t))) := by
                apply sumN_ext
                intro j _
                ring
        _ = inv_sN * sumN N (fun j => Phi s j * sumN S_feat (fun t => Phi t j * c_kern t)) := by
                exact sumN_scale_l N inv_sN
                  (fun j => Phi s j * sumN S_feat (fun t => Phi t j * c_kern t))
    have hinner :
        sumN N (fun j => Phi s j * sumN S_feat (fun t => Phi t j * c_kern t))
          = sumN N (fun j => sumN S_feat (fun t => Phi s j * (Phi t j * c_kern t))) := by
      apply sumN_ext
      intro j _
      exact (sumN_scale_l S_feat (Phi s j) (fun t => Phi t j * c_kern t)).symm
    have hcomm :
        sumN N (fun j => sumN S_feat (fun t => Phi s j * (Phi t j * c_kern t)))
          = sumN S_feat (fun t => sumN N (fun j => Phi s j * (Phi t j * c_kern t))) := by
      exact sumN_comm N S_feat (fun j t => Phi s j * (Phi t j * c_kern t))
    have hscale_t : ∀ t,
        sumN N (fun j => Phi s j * (Phi t j * c_kern t))
          = (sumN N (fun j => Phi s j * Phi t j)) * c_kern t := by
      intro t
      calc
        sumN N (fun j => Phi s j * (Phi t j * c_kern t))
            = sumN N (fun j => (Phi s j * Phi t j) * c_kern t) := by
                apply sumN_ext
                intro j _
                ring
        _ = (sumN N (fun j => Phi s j * Phi t j)) * c_kern t := by
                exact sumN_scale_r N (c_kern t) (fun j => Phi s j * Phi t j)
    have hswap2 :
        sumN S_feat (fun t => sumN N (fun j => Phi s j * (Phi t j * c_kern t)))
          = sumN S_feat (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_kern t) := by
      apply sumN_ext
      intro t _
      exact hscale_t t
    have hfac :
        (inv_sN * inv_sN) *
            sumN S_feat (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_kern t)
          = sumN S_feat (fun t =>
              ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi t j)) * c_kern t) := by
      rw [← sumN_scale_l S_feat (inv_sN * inv_sN)
        (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_kern t)]
      apply sumN_ext
      intro t _
      ring
    calc
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S_feat (fun t => Phi t j * c_kern t)))
          = inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN S_feat (fun t => Phi t j * c_kern t))) := by
              rw [hpull1]
      _ = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S_feat (fun t => Phi t j * c_kern t)) := by
              ring
      _ = (inv_sN * inv_sN) * sumN N (fun j => sumN S_feat (fun t => Phi s j * (Phi t j * c_kern t))) := by
              rw [hinner]
      _ = (inv_sN * inv_sN) * sumN S_feat (fun t => sumN N (fun j => Phi s j * (Phi t j * c_kern t))) := by
              rw [hcomm]
      _ = (inv_sN * inv_sN) * sumN S_feat (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_kern t) := by
              rw [hswap2]
      _ = sumN S_feat (fun t => ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi t j)) * c_kern t) := by
              exact hfac
  dsimp only at hEq
  dsimp only
  exact ⟨hEq.1, hEq.2.1, hEq.2.2, hK⟩

end V0210Cert
