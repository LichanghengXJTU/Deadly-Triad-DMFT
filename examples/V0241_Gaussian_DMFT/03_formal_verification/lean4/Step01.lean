import DMFTFoundations

noncomputable section

namespace V0241Cert

open DMFTFoundations

theorem v0241_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho_pair :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    hrho_pair.1.trans hrho_pair.2
  have hcomm :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
    sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hrow :
      ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    rw [sumN_scale_l]
    rw [hP s hs]
    ring
  have hweighted :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => p_cur s) :=
    sumN_ext S_cnt
      (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
      (fun s => p_cur s)
      (fun s hs => hrow s hs)
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    rw [hcomm]
    rw [hweighted]
    rw [hp]
  exact ⟨hfgf, hrho, hmass⟩

end V0241Cert
