import DMFTFoundations

noncomputable section

namespace V0264Cert

open DMFTFoundations

theorem v0264_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : Vec) (P_mu : Mat)
    (hprob : sumN S p_cur = 1)
    (hrow : ∀ s, s < S → sumN S (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
        = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S (fun sp => sumN S (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact h02.1.trans h02.2
    · have hcomm :
          sumN S (fun sp => sumN S (fun s => p_cur s * P_mu s sp))
            = sumN S (fun s => sumN S (fun sp => p_cur s * P_mu s sp)) := by
        exact sumN_comm S S (fun sp s => p_cur s * P_mu s sp)
      have hinner : ∀ s, s < S →
          sumN S (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        rw [sumN_scale_l S (p_cur s) (fun sp => P_mu s sp)]
        rw [hrow s hs]
        ring
      have houter :
          sumN S (fun s => sumN S (fun sp => p_cur s * P_mu s sp)) = sumN S p_cur := by
        exact sumN_ext S
          (fun s => sumN S (fun sp => p_cur s * P_mu s sp))
          p_cur
          (fun s hs => hinner s hs)
      calc
        sumN S (fun sp => sumN S (fun s => p_cur s * P_mu s sp))
            = sumN S (fun s => sumN S (fun sp => p_cur s * P_mu s sp)) := hcomm
        _ = sumN S p_cur := houter
        _ = 1 := hprob

end V0264Cert

end
