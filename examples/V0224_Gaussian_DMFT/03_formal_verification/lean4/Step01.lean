import DMFTFoundations

noncomputable section

namespace V0224Cert

open DMFTFoundations

theorem v0224_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi tau : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (htau : tau = m_mu - m_pi)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (hpsum : sumN S_cnt p_cur = 1)
    (hProw : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu tau xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have hrho :
          rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
            rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
            rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
        eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      rw [htau]
      exact hrho.1.trans hrho.2
    · have hstep :
          ∀ s, s < S_cnt →
            sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        calc
          sumN S_cnt (fun sp => p_cur s * P_mu s sp)
              = p_cur s * sumN S_cnt (P_mu s) := by
                rw [sumN_scale_l]
          _ = p_cur s * 1 := by rw [hProw s hs]
          _ = p_cur s := by ring
      have hswap :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
            sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
        (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      rw [hswap]
      have hred :
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
            sumN S_cnt p_cur :=
        sumN_ext S_cnt
          (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          p_cur hstep
      rw [hred]
      exact hpsum

end V0224Cert
