import DMFTFoundations

noncomputable section

namespace V0226Cert

open DMFTFoundations

theorem v0226_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega) (L N M : Nat)
    (X_traj : Omega → Nat → Param3)
    (S_cnt : Nat) (p_cur : Nat → Real) (P_mu : Nat → Nat → Real)
    (m_pi m_mu sig_pi sig_mu xi : Real)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  constructor
  · have h02 :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
      eq02_v0001_gaussian_importance_ratio
        m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h02.1.trans h02.2
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
      rw [sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)]
      apply sumN_ext
      intro i hi
      exact sumN_scale_l S_cnt (p_cur i) (fun sp => P_mu i sp)
    have hred :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) =
        sumN S_cnt p_cur := by
      apply sumN_ext
      intro i hi
      rw [hP i hi, mul_one]
    exact hswap.trans (hred.trans hp)

end V0226Cert
