import DMFTFoundations

noncomputable section

namespace V0262Cert

open DMFTFoundations

theorem v0262_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hsum : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have hrho := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact hrho.1.trans hrho.2
    · have hswap :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
            sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
        exact sumN_comm S_cnt S_cnt (fun i j => p_cur j * P_mu j i)
      have hinner :
          ∀ s, s < S_cnt →
            sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        have hfactor :
            sumN S_cnt (fun sp => p_cur s * P_mu s sp) =
              p_cur s * sumN S_cnt (P_mu s) := by
          exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
        calc
          sumN S_cnt (fun sp => p_cur s * P_mu s sp)
              = p_cur s * sumN S_cnt (P_mu s) := hfactor
          _ = p_cur s * 1 :=
                congrArg (fun x : ℝ => p_cur s * x) (hrow s hs)
          _ = p_cur s := mul_one (p_cur s)
      have hcollapse :
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
            sumN S_cnt p_cur := by
        exact sumN_ext S_cnt
          (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          p_cur
          hinner
      calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
        _ = sumN S_cnt p_cur := hcollapse
        _ = 1 := hsum

end V0262Cert

end
