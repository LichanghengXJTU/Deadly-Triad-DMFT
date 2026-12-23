import DMFTFoundations

noncomputable section

namespace V0149Cert

open DMFTFoundations

theorem v0149_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨(1 : ℝ), (0 : ℝ)⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have hratio := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact hratio.1.trans hratio.2
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    rw [hswap]
    have hinner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l]
      rw [hP s hs]
      exact mul_one (p_cur s)
    have hsum :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur :=
      sumN_ext S_cnt _ _ hinner
    rw [hsum]
    exact hp

end V0149Cert
