import DMFTFoundations

noncomputable section

namespace V0011Cert

open DMFTFoundations

theorem v0011_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho' :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    hrho.1.trans hrho.2
  have hinner : ∀ s, s < S_cnt →
      sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    rw [sumN_scale_l]
    rw [hrow s hs]
    ring
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              exact hinner s hs
      _ = 1 := hp
  exact And.intro hfgf (And.intro hrho' hmarkov)

end V0011Cert
