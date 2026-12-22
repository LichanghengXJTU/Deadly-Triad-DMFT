import DMFTFoundations

noncomputable section

namespace V0047Cert

open DMFTFoundations

theorem v0047_step01_fgf_and_rho_identity
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  constructor
  · exact eq05_fgf_zero_source_normalization (Omega := Omega) E L N M X_traj
  · constructor
    · have h02 :
          rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
            rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
            rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
        eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact h02.1.trans h02.2
    · have hswap :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
            sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
        sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      have hinner :
          ∀ s, s < S_cnt →
            sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        calc
          sumN S_cnt (fun sp => p_cur s * P_mu s sp)
              = p_cur s * sumN S_cnt (P_mu s) :=
                sumN_scale_l S_cnt (p_cur s) (P_mu s)
          _ = p_cur s * 1 := by
                rw [hrow s hs]
          _ = p_cur s := mul_one (p_cur s)
      have hsum :
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
            sumN S_cnt p_cur :=
        sumN_ext S_cnt
          (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          p_cur hinner
      calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
        _ = sumN S_cnt p_cur := hsum
        _ = 1 := hp

end V0047Cert
