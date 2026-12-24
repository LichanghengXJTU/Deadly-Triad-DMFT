import DMFTFoundations

noncomputable section

namespace V0222Cert

open DMFTFoundations

theorem v0222_step01_fgf_and_rho_identity
    {Omega : Type}
    (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi)
    (hsmu : 0 < sig_mu)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hFGF : FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have hPair :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hRho :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    hPair.1.trans hPair.2
  have hMass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
              sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) :=
              sumN_ext S_cnt
                (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
                (fun s => p_cur s * sumN S_cnt (P_mu s))
                (fun s _ => sumN_scale_l S_cnt (p_cur s) (P_mu s))
      _ = sumN S_cnt p_cur :=
              sumN_ext S_cnt
                (fun s => p_cur s * sumN S_cnt (P_mu s))
                (fun s => p_cur s)
                (fun s hs =>
                  (congrArg (fun y => p_cur s * y) (hP_row s hs)).trans
                    (mul_one (p_cur s)))
      _ = 1 := hp_cur
  exact ⟨hFGF, hRho, hMass⟩

end V0222Cert
