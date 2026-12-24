import DMFTFoundations

noncomputable section

namespace V0235Cert

open DMFTFoundations

theorem v0235_step01_fgf_and_rho_identity
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : Vec)
    (P_mu : Mat)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hE_one : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hspi : 0 < sig_pi)
    (hsmu : 0 < sig_mu)
    (hprob : sumN S_cnt p_cur = 1)
    (hstoch : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) ∧
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hZ :
      FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) := by
    exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h02.1.trans h02.2
  have hM :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have hfactor :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
      apply sumN_ext
      intro s hs
      exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
    have hrow :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s))
          = sumN S_cnt (fun s => p_cur s * (1 : ℝ)) := by
      apply sumN_ext
      intro s hs
      rw [hstoch s hs]
    have hone :
        sumN S_cnt (fun s => p_cur s * (1 : ℝ)) = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      rw [mul_one]
    exact hswap.trans (hfactor.trans (hrow.trans (hone.trans hprob)))
  exact ⟨hZ, hrho, hM⟩

end V0235Cert
