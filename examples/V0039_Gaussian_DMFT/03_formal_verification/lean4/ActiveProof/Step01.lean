import DMFTFoundations

noncomputable section

namespace V0039Cert

open DMFTFoundations

theorem v0039_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (h_p : sumN S_cnt p_cur = 1)
    (h_P : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · exact (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).1.trans
      (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).2
  · rw [← sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)]
    have h_inner : ∀ s, s < S_cnt → sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l S_cnt (p_cur s) (P_mu s), h_P s hs]
      ring
    rw [sumN_ext S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) p_cur h_inner, h_p]

end V0039Cert
