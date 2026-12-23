import DMFTFoundations

noncomputable section

namespace V0163Cert

open DMFTFoundations

theorem v0163_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : Vec) (P_mu : ℕ → Vec)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have hg := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact hg.1.trans hg.2
    · have hswap :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
            sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
        exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      have hrow : ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        rw [sumN_scale_l S_cnt (p_cur s) (P_mu s)]
        rw [hP s hs]
        exact mul_one (p_cur s)
      have hcollapse :
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
            sumN S_cnt p_cur := by
        apply sumN_ext
        intro s hs
        exact hrow s hs
      rw [hswap, hcollapse]
      exact hp

end V0163Cert
