import DMFTFoundations

noncomputable section

namespace V0206Cert

open DMFTFoundations

theorem v0206_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), (0 : ℝ)⟩) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have hrho := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact hrho.1.trans hrho.2
    · calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
                exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
        _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
                apply sumN_ext
                intro s hs
                exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
        _ = sumN S_cnt (fun s => p_cur s * 1) := by
                apply sumN_ext
                intro s hs
                rw [hP s hs]
        _ = sumN S_cnt p_cur := by
                apply sumN_ext
                intro s hs
                rw [mul_one]
        _ = 1 := hp

end V0206Cert
