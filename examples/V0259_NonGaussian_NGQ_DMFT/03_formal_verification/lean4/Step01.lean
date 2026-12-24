import DMFTFoundations

noncomputable section

namespace V0259Cert

open DMFTFoundations

theorem v0259_ngq_step01_markov_trace_fgf
    (m_pi m_mu sig_pi sig_mu xi : ℝ) (hpi : 0 < sig_pi) (hmu : 0 < sig_mu)
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param4)
    (h_norm : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
      (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
       = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
       rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi
       = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              rw [h_row s hs]
              ring
      _ = 1 := h_norm
  · constructor
    · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
    · exact eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hpi hmu

end V0259Cert

end
