import DMFTFoundations

noncomputable section

namespace V0188Cert

open DMFTFoundations

theorem v0188_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu tau xi a : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (ha : a = m_mu + sig_mu * xi)
    (htau : tau = m_mu - m_pi)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu a =
      rho_expanded_tau_xi sig_pi sig_mu tau xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    have hrho :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
      h02.1.trans h02.2
    rw [ha, htau]
    exact hrho
  · have hinner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      have hscale := sumN_scale_l S_cnt (p_cur s) (P_mu s)
      rw [hscale, hrow s hs, mul_one]
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt p_cur := by
              exact sumN_ext S_cnt
                (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
                p_cur hinner
      _ = 1 := hp

end V0188Cert
