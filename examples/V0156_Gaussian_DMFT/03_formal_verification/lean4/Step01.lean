import DMFTFoundations

noncomputable section

namespace V0156Cert

open DMFTFoundations

theorem v0156_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3) (J : ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ComplexVal.mk 1 0 ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hF : FGF_Z E L N M X_traj zero_sources = ComplexVal.mk 1 0 := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hRho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    have h := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h.1.trans h.2
  have hMarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have hstep :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
      apply sumN_ext
      intro s hs
      exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
    have hstep2 :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) =
          sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      rw [hP s hs, mul_one]
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := hstep
      _ = sumN S_cnt p_cur := hstep2
      _ = 1 := hp
  exact ⟨hF, hRho, hMarkov⟩

end V0156Cert
