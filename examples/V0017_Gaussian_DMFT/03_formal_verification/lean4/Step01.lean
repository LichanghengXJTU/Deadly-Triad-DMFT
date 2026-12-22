import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

theorem v0017_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hF : FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hrho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    h02.1.trans h02.2
  have hinner : ∀ s, s < S_cnt →
      sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    have hscale :
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) =
          p_cur s * sumN S_cnt (fun sp => P_mu s sp) :=
      sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
    have h1 :
        p_cur s * sumN S_cnt (fun sp => P_mu s sp) =
          p_cur s * 1 :=
      congrArg (fun t : ℝ => p_cur s * t) (hP s hs)
    have h2 : p_cur s * 1 = p_cur s := mul_one (p_cur s)
    exact hscale.trans (h1.trans h2)
  have hsum :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt p_cur :=
    sumN_ext S_cnt
      (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
      p_cur hinner
  have hcomm :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) :=
    sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)
  have hmarkov :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm.symm
      _ = sumN S_cnt p_cur := hsum
      _ = 1 := hp
  exact ⟨hF, ⟨hrho, hmarkov⟩⟩

end V0017Cert
