import DMFTFoundations

noncomputable section

namespace V0219Cert

open DMFTFoundations

theorem v0219_step01_fgf_and_rho_identity
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : Vec)
    (P_mu : Mat)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi)
    (hsmu : 0 < sig_mu)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) ∧
    ((rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
     (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)) := by
  have hfgf : FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ := by
    exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hrho_pair :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    calc
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
          = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi := hrho_pair.1
      _ = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := hrho_pair.2
  have hswap :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hinner : ∀ s, s < S_cnt →
      sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    have hscale := sumN_scale_l S_cnt (p_cur s) (P_mu s)
    have hrow_s := hrow s hs
    calc
      sumN S_cnt (fun sp => p_cur s * P_mu s sp)
          = p_cur s * sumN S_cnt (P_mu s) := hscale
      _ = p_cur s * 1 := by rw [hrow_s]
      _ = p_cur s := by rw [mul_one]
  have hsum :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        = sumN S_cnt p_cur := by
    apply sumN_ext
    intro s hs
    exact hinner s hs
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt p_cur := hsum
      _ = 1 := hp_norm
  exact ⟨hfgf, ⟨hrho, hmarkov⟩⟩

end V0219Cert
