import DMFTFoundations

noncomputable section

namespace V0171Cert

open DMFTFoundations

theorem v0171_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hFGF : FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ :=
    eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hRatioPair := eq02_v0001_gaussian_importance_ratio
    (m_pi := m_pi) (m_mu := m_mu) (sig_pi := sig_pi) (sig_mu := sig_mu) (xi := xi)
    hspi hsmu
  have hRatio :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    hRatioPair.1.trans hRatioPair.2
  have hInner :
      ∀ s, s < S_cnt → sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    rw [sumN_scale_l S_cnt (p_cur s) (P_mu s)]
    rw [hP s hs]
    exact mul_one (p_cur s)
  have hMarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              exact hInner s hs
      _ = 1 := hp
  exact ⟨hFGF, hRatio, hMarkov⟩

end V0171Cert
