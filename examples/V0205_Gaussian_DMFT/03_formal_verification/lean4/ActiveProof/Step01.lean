import DMFTFoundations

noncomputable section

namespace V0205Cert

open DMFTFoundations

theorem v0205_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : Vec) (P_mu : Mat)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_stoch : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have hRatio :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
        eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact Eq.trans hRatio.1 hRatio.2
  · have hInner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
      rw [hP_stoch s hs, mul_one]
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
              sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) :=
              sumN_ext S_cnt
                (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
                (fun s => p_cur s)
                (fun s hs => hInner s hs)
      _ = 1 := hp_norm

end V0205Cert

end
