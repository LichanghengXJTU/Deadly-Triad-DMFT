import DMFTFoundations

noncomputable section

namespace V0022Cert

open DMFTFoundations

theorem v0022_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hratio := eq02_v0001_gaussian_importance_ratio
    m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    calc
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
          = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi := hratio.1
      _ = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := hratio.2
  have hswap := sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact hswap.symm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
              apply sumN_ext
              intro s hs
              rw [hrow s hs]
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              rw [mul_one]
      _ = 1 := hp
  exact ⟨hfgf, hrho, hmass⟩

end V0022Cert
