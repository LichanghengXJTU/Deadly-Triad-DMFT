import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

theorem v0038_step01_fgf_and_rho_identity
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · have h02 :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
      eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h02.1.trans h02.2
  · rw [sumN_comm S_cnt S_cnt (fun (sp s : ℕ) => p_cur s * P_mu s sp)]
    have hinner : ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      calc
        sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (P_mu s) :=
              sumN_scale_l S_cnt (p_cur s) (P_mu s)
        _ = p_cur s * 1 := congrArg (fun t => p_cur s * t) (hP s hs)
        _ = p_cur s := mul_one (p_cur s)
    have hswapped :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur := by
      apply sumN_ext
      intro i hi
      exact hinner i hi
    exact hswapped.trans hp

end V0038Cert
