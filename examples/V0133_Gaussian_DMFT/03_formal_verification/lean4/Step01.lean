import DMFTFoundations

noncomputable section

namespace V0133Cert

open DMFTFoundations

theorem v0133_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : Mat)
    (hpc : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    ((rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
     (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)) := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
            apply sumN_ext
            intro s hs
            exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
      _ = sumN S_cnt (fun s => p_cur s) := by
            apply sumN_ext
            intro s hs
            rw [hrow s hs, mul_one]
      _ = 1 := hpc
  exact ⟨hfgf, ⟨hrho, hmarkov⟩⟩

end V0133Cert
