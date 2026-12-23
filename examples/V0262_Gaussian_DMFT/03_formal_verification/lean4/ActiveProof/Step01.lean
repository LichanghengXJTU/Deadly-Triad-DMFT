import DMFTFoundations

noncomputable section

namespace V0262Cert

open DMFTFoundations

theorem v0262_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hprob : sumN S_cnt p_cur = 1)
    (hrows : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal)) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · have hratio := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact Eq.trans hratio.1 hratio.2
  · have hcomm :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) :=
      sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)
    have hinner :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
      apply sumN_ext
      intro s hs
      exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
    have hrowfun :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) =
        sumN S_cnt (fun s => p_cur s * 1) := by
      apply sumN_ext
      intro s hs
      exact congrArg (fun x => p_cur s * x) (hrows s hs)
    have hones :
        sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      exact mul_one (p_cur s)
    have hchain :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) = 1 := by
      calc
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := hinner
        _ = sumN S_cnt (fun s => p_cur s * 1) := hrowfun
        _ = sumN S_cnt p_cur := hones
        _ = 1 := hprob
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm.symm
      _ = 1 := hchain

end V0262Cert
