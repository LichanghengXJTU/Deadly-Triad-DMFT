import DMFTFoundations

noncomputable section

namespace V0151Cert

open DMFTFoundations

theorem v0151_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (h_prob : sumN S_cnt p_cur = 1)
    (h_rows : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  constructor
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  constructor
  · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h02.1.trans h02.2
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              rw [sumN_scale_l S_cnt (p_cur s) (P_mu s)]
              rw [h_rows s hs]
              exact mul_one (p_cur s)
      _ = 1 := by
              simpa using h_prob

end V0151Cert
