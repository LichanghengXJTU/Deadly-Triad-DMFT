import DMFTFoundations

noncomputable section

namespace V0252Cert

open DMFTFoundations

theorem v0252_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : Vec) (P_mu : Mat)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf :
      FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hpair :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    exact Eq.trans hpair.1 hpair.2
  have hinner :
      ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    calc
      sumN S_cnt (fun sp => p_cur s * P_mu s sp)
          = p_cur s * sumN S_cnt (P_mu s) := by
              exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
      _ = p_cur s * 1 := by
              rw [hP_row s hs]
      _ = p_cur s := by
              exact mul_one (p_cur s)
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s) := by
              exact sumN_ext S_cnt
                (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
                p_cur hinner
      _ = 1 := hp_norm
  exact And.intro hfgf (And.intro hrho hmass)

end V0252Cert
