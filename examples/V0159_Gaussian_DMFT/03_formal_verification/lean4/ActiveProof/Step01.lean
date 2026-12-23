import DMFTFoundations

noncomputable section

namespace V0159Cert

open DMFTFoundations

theorem v0159_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu tau sig_pi sig_mu xi : ℝ)
    (p_cur : Vec) (P_mu : ℕ → Vec)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (htau : tau = m_mu - m_pi)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu tau xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · constructor
    · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      have htrans :
          rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
            = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
        h02.1.trans h02.2
      calc
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
            = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := htrans
        _ = rho_expanded_tau_xi sig_pi sig_mu tau xi := by
          rw [htau]
    · have hcomm :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
        sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      have hinner : ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        rw [sumN_scale_l S_cnt (p_cur s) (P_mu s)]
        rw [hrow s hs]
        rw [mul_one]
      have houter :
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
            = sumN S_cnt p_cur :=
        sumN_ext S_cnt
          (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          p_cur hinner
      rw [hcomm]
      exact houter.trans hp

end V0159Cert
end
