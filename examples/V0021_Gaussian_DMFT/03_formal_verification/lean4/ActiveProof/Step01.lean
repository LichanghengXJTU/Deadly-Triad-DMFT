import DMFTFoundations

noncomputable section

namespace V0021Cert

open DMFTFoundations

theorem v0021_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (h_p : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hZ : FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho1 :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi := by
    exact (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).1
  have hrho2 :
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).2
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact hrho1.trans hrho2
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have hinner :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s) := by
      apply sumN_ext
      intro s hs
      rw [sumN_scale_l]
      rw [h_row s hs]
      ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt (fun s => p_cur s) := hinner
      _ = 1 := h_p
  exact And.intro hZ (And.intro hrho hmarkov)

end V0021Cert

end
