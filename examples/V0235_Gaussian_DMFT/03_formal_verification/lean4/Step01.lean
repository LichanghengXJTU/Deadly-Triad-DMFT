import DMFTFoundations

noncomputable section

namespace V0235Cert

open DMFTFoundations

theorem v0235_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ({ re_part := 1, im_part := 0 } : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hF :
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ({ re_part := 1, im_part := 0 } : ComplexVal) :=
    eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hR0 :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hR :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    Eq.trans hR0.1 hR0.2
  have hM :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt p_cur := by
              exact sumN_ext S_cnt
                (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
                p_cur
                (by
                  intro s hs
                  calc
                    sumN S_cnt (fun sp => p_cur s * P_mu s sp)
                        = p_cur s * sumN S_cnt (P_mu s) := by
                            exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
                    _ = p_cur s * 1 := by rw [hP s hs]
                    _ = p_cur s := by rw [mul_one])
      _ = 1 := hp
  exact ⟨hF, hR, hM⟩

end V0235Cert
