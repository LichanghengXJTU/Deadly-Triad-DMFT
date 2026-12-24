import DMFTFoundations

noncomputable section

namespace V0207Cert

open DMFTFoundations

theorem v0207_step01_fgf_and_rho_identity
    (Omega : Type*) (E : NormExpectation Omega)
    (hEnorm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hPair :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
      rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact hPair.1.trans hPair.2
  have hswap :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hinner :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        = sumN S_cnt p_cur := by
    apply sumN_ext
    intro s hs
    rw [sumN_scale_l S_cnt (p_cur s) (P_mu s)]
    rw [hP s hs]
    ring
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    exact hswap.trans (hinner.trans hp)
  exact And.intro hfgf (And.intro hrho hmass)

end V0207Cert
