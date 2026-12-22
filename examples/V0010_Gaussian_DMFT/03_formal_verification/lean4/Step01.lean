import DMFTFoundations

noncomputable section

namespace V0010Cert

open DMFTFoundations

theorem v0010_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hsum : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have h02 := eq02_v0001_gaussian_importance_ratio
    m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    Eq.trans h02.1 h02.2
  have hcomm :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
    sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hscale :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
    apply sumN_ext
    intro i hi
    exact sumN_scale_l S_cnt (p_cur i) (P_mu i)
  have hrow_rewrite :
      sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) =
        sumN S_cnt (fun s => p_cur s * 1) := by
    apply sumN_ext
    intro i hi
    rw [hrow i hi]
  have hone :
      sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
    apply sumN_ext
    intro i hi
    exact mul_one (p_cur i)
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := hscale
      _ = sumN S_cnt (fun s => p_cur s * 1) := hrow_rewrite
      _ = sumN S_cnt p_cur := hone
      _ = 1 := hsum
  exact ⟨hfgf, hrho, hmarkov⟩

end V0010Cert
