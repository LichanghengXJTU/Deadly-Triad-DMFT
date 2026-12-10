import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

theorem v0017_step01_fgf_and_rho_identity
    (Omega : Type*) (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · calc
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
          = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi :=
            (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).1
      _ = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
            (eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu).2
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun a => sumN S_cnt (fun j => p_cur a * P_mu a j)) :=
            (sumN_comm S_cnt S_cnt (fun a j => p_cur a * P_mu a j)).symm
      _ = sumN S_cnt p_cur := by
            refine sumN_ext S_cnt (fun a => sumN S_cnt (fun j => p_cur a * P_mu a j)) p_cur ?_
            intro a ha
            change sumN S_cnt (fun j => p_cur a * P_mu a j) = p_cur a
            rw [sumN_scale_l S_cnt (p_cur a) (P_mu a), hP a ha, mul_one]
      _ = 1 := hp

end V0017Cert
