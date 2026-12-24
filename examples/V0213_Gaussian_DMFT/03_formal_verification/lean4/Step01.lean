import DMFTFoundations

noncomputable section

namespace V0213Cert

open DMFTFoundations

theorem v0213_step01_fgf_and_rho_identity
    {Ω : Type*} (E : NormExpectation Ω)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Ω → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf :
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ :=
    eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hratio :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact Eq.trans hratio.1 hratio.2
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
            apply sumN_ext
            intro s hs
            exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
            apply sumN_ext
            intro s hs
            rw [hP_row s hs]
      _ = sumN S_cnt (fun s => p_cur s) := by
            apply sumN_ext
            intro s hs
            rw [mul_one]
      _ = 1 := hp_norm
  refine ⟨hfgf, hrho, hmass⟩

end V0213Cert
