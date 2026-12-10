import DMFTFoundations

noncomputable section

namespace V0010Cert

open DMFTFoundations

theorem v0010_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · constructor
    · have hpair := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact hpair.1.trans hpair.2
    · have hcomm :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
            sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
        exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      have hfactor : ∀ s,
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) =
            p_cur s * sumN S_cnt (P_mu s) := by
        intro s
        exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
      have hrewrite :
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
            sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
        apply sumN_ext
        intro s hs
        dsimp only
        exact hfactor s
      have hones :
          sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) =
            sumN S_cnt (fun s => p_cur s * 1) := by
        apply sumN_ext
        intro s hs
        dsimp only
        rw [hrow s hs]
      have hscale : sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
        apply sumN_ext
        intro s hs
        dsimp only
        ring
      calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
        _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := hrewrite
        _ = sumN S_cnt (fun s => p_cur s * 1) := hones
        _ = sumN S_cnt p_cur := hscale
        _ = 1 := hp

end V0010Cert
