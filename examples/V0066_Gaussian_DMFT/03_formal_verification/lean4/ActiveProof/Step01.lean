import DMFTFoundations

noncomputable section

namespace V0066Cert

open DMFTFoundations

theorem v0066_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have h_fgf :
      FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) := by
    exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have h_rho_pair :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have h_rho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    calc
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
          = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi := h_rho_pair.1
      _ = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := h_rho_pair.2
  have h_comm :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have h_inner :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
    apply sumN_ext
    intro s hs
    exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
  have h_rows :
      sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s))
        = sumN S_cnt (fun s => p_cur s) := by
    apply sumN_ext
    intro s hs
    rw [hP s hs]
    exact mul_one (p_cur s)
  have h_markov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    rw [h_comm, h_inner, h_rows, hp]
  exact ⟨h_fgf, h_rho, h_markov⟩

end V0066Cert
