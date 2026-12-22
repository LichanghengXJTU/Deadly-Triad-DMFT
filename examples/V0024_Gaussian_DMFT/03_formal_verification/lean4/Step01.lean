import DMFTFoundations

noncomputable section

namespace V0024Cert

open DMFTFoundations

theorem v0024_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu tau xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (htau : tau = m_mu - m_pi)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu tau xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have h_rho := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    have h_density :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := h_rho.1.trans h_rho.2
    simpa [htau] using h_density
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
    have hinner :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s * 1) := by
      apply sumN_ext
      intro s hs
      calc
        sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (P_mu s) := by
                exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
        _ = p_cur s * 1 := by rw [hP s hs]
    have hmul :
        sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      exact mul_one (p_cur s)
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt (fun s => p_cur s * 1) := hinner
      _ = sumN S_cnt p_cur := hmul
      _ = 1 := hp

end V0024Cert
