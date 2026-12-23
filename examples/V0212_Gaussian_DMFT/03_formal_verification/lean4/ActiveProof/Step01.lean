import DMFTFoundations

noncomputable section

namespace V0212Cert

open DMFTFoundations

theorem v0212_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hpmass : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf : FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) := by
    exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hratio_pair := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hratio :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact hratio_pair.1.trans hratio_pair.2
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              rw [sumN_scale_l S_cnt (p_cur s) (P_mu s), hrow s hs, mul_one]
      _ = 1 := hpmass
  exact ⟨hfgf, hratio, hmass⟩

end V0212Cert
