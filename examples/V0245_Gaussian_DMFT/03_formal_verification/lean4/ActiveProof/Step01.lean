import DMFTFoundations

noncomputable section

namespace V0245Cert

open DMFTFoundations

theorem v0245_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (h_sig_pi : 0 < sig_pi)
    (h_sig_mu : 0 < sig_mu)
    (p_cur : Vec) (P_mu : Mat)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have hratio :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
      eq02_v0001_gaussian_importance_ratio
        m_pi m_mu sig_pi sig_mu xi h_sig_pi h_sig_mu
    exact hratio.1.trans hratio.2
  · have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
    rw [hcomm]
    have hinner :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => p_cur s) := by
      apply sumN_ext
      intro s hs
      have hscale := sumN_scale_l S_cnt (p_cur s) (P_mu s)
      rw [hscale, hP_row s hs, mul_one]
    rw [hinner]
    exact hp_norm

end V0245Cert

end
