import DMFTFoundations

noncomputable section

namespace V0214Cert

open DMFTFoundations

theorem v0214_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h02.1.trans h02.2
  · have h_inner : ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l S_cnt (p_cur s) (P_mu s), hP_row s hs, mul_one]
    have h_swap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have h_red :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => p_cur s) := by
      exact sumN_ext S_cnt
        (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        (fun s => p_cur s)
        (by
          intro s hs
          exact h_inner s hs)
    exact h_swap.trans (h_red.trans hp_norm)

end V0214Cert

end
