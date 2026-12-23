import DMFTFoundations
noncomputable section
namespace V0153Cert
open DMFTFoundations

theorem v0153_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M D4 : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hrows : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal)) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
     rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  have hMarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
            apply sumN_ext
            intro s hs
            exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
            apply sumN_ext
            intro s hs
            rw [hrows s hs]
      _ = sumN S_cnt p_cur := by
            apply sumN_ext
            intro s hs
            exact mul_one (p_cur s)
      _ = 1 := hp
  refine ⟨?_, ?_, ?_⟩
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · exact eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  · exact hMarkov

end V0153Cert
end
