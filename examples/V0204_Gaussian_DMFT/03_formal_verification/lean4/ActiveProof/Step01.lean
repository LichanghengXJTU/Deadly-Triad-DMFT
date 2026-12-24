import DMFTFoundations

noncomputable section

namespace V0204Cert

open DMFTFoundations

theorem v0204_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hpcur : sumN S_cnt p_cur = 1)
    (hProw : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have hratio := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact hratio.1.trans hratio.2
  · have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    rw [hcomm]
    have hinner :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
      apply sumN_ext
      intro s hs
      exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
    rw [hinner]
    have hrowfun :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s))
          = sumN S_cnt (fun s => p_cur s * (1 : ℝ)) := by
      apply sumN_ext
      intro s hs
      rw [hProw s hs]
    rw [hrowfun]
    have hmulone :
        sumN S_cnt (fun s => p_cur s * (1 : ℝ)) = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      ring
    rw [hmulone]
    exact hpcur
end V0204Cert
