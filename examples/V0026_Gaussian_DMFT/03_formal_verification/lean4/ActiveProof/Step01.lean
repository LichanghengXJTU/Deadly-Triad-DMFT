import DMFTFoundations

noncomputable section

namespace V0026Cert

open DMFTFoundations

theorem v0026_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : Mat)
    (h_p : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact h02.1.trans h02.2
    · have h_swap :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
        exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      have h_s :
          ∀ s, s < S_cnt →
            sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        rw [sumN_scale_l]
        rw [h_row s hs]
        ring
      have h_replace :
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
            = sumN S_cnt p_cur := by
        apply sumN_ext
        intro s hs
        exact h_s s hs
      calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := h_swap
        _ = sumN S_cnt p_cur := h_replace
        _ = 1 := h_p

end V0026Cert

end
