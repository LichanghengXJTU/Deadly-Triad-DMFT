import DMFTFoundations

noncomputable section

namespace V0202Cert

open DMFTFoundations

theorem v0202_step01_fgf_and_rho_identity
    {Omega : Type*}
    (E : NormExpectation Omega)
    (hE : E.E_val (fun _ => (1 : ℝ)) = 1)
    (L N M D4 : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (S_cnt : ℕ)
    (p_cur : Vec)
    (P_mu : ℕ → Vec)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi)
    (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hF : FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) :=
    eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hR : rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
      = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi := by
    have h02 :
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
            = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi
            = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
      eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact h02.1.trans h02.2
  have hK : sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
      sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have hinner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      have hsrow : sumN S_cnt (fun sp => P_mu s sp) = 1 := hP s hs
      calc
        sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (fun sp => P_mu s sp) :=
              sumN_scale_l S_cnt (p_cur s) (P_mu s)
        _ = p_cur s * 1 := by rw [hsrow]
        _ = p_cur s := by ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
      _ = sumN S_cnt (fun s => p_cur s) :=
            sumN_ext S_cnt
              (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
              (fun s => p_cur s)
              (fun s hs => hinner s hs)
      _ = 1 := hp
  exact ⟨hF, hR, hK⟩

end V0202Cert
