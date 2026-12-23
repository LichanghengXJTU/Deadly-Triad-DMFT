import DMFTFoundations

noncomputable section

namespace V0246Cert

open DMFTFoundations

theorem v0246_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have h1 :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi :=
        (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).1
    have h2 :
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
        (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).2
    exact h1.trans h2
  · have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
        (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
    have hscale :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
      apply sumN_ext
      intro s hs
      exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
    have hrow' :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) =
          sumN S_cnt (fun s => p_cur s * 1) := by
      apply sumN_ext
      intro s hs
      rw [hrow s hs]
    have hone :
        sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      ring
    exact hcomm.trans (hscale.trans (hrow'.trans (hone.trans hp)))

end V0246Cert
