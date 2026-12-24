import DMFTFoundations

noncomputable section

namespace V0221Cert

open DMFTFoundations

theorem v0221_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ)
    (P_mu : Mat)
    (m_pi m_mu sig_pi sig_mu tau xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (htau : tau = m_mu - m_pi)
    (h_norm : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu tau xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · constructor
    · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      rw [htau]
      exact h02.1.trans h02.2
    · calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
              sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
        _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              rw [sumN_scale_l S_cnt (p_cur s) (P_mu s), h_row s hs, mul_one]
        _ = 1 := h_norm

end V0221Cert
