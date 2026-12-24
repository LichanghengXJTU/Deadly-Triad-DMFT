import DMFTFoundations

noncomputable section

namespace V0247Cert

open DMFTFoundations

theorem v0247_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho_pair :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact Eq.trans hrho_pair.1 hrho_pair.2
  have hinner : ∀ s, s < S_cnt →
      sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    rw [sumN_scale_l S_cnt (p_cur s) (P_mu s)]
    rw [hP_row s hs]
    exact mul_one (p_cur s)
  have hcomm :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hcollapse :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt p_cur := by
    apply sumN_ext
    intro i hi
    exact hinner i hi
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    rw [hcomm, hcollapse, hp_norm]
  exact ⟨hfgf, hrho, hmass⟩

end V0247Cert
