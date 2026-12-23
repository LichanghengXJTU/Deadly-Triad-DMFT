import DMFTFoundations

noncomputable section

namespace V0161Cert

open DMFTFoundations

theorem v0161_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hgauss := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact Eq.trans hgauss.1 hgauss.2
  have h_swap :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have h_inner :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
    apply sumN_ext
    intro s hs
    exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
  have h_rows :
      sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) =
        sumN S_cnt (fun s => p_cur s * (1 : ℝ)) := by
    apply sumN_ext
    intro s hs
    rw [hP_row s hs]
  have h_one :
      sumN S_cnt (fun s => p_cur s * (1 : ℝ)) = sumN S_cnt p_cur := by
    apply sumN_ext
    intro s hs
    ring
  have h_markov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := h_swap
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := h_inner
      _ = sumN S_cnt (fun s => p_cur s * (1 : ℝ)) := h_rows
      _ = sumN S_cnt p_cur := h_one
      _ = 1 := hp_sum
  exact And.intro hfgf (And.intro hrho h_markov)

end V0161Cert
