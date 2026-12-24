import DMFTFoundations

noncomputable section

namespace V0225Cert

open DMFTFoundations

theorem v0225_step01_fgf_and_rho_identity
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi)
    (hsmu : 0 < sig_mu)
    (S_cnt : ℕ)
    (p_cur : Vec)
    (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hrow_swap :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
    exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hfactor :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
    exact sumN_ext S_cnt
      (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
      (fun s => p_cur s * sumN S_cnt (P_mu s))
      (fun s _ => sumN_scale_l S_cnt (p_cur s) (P_mu s))
  have hrows :
      sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s))
        = sumN S_cnt (fun s => p_cur s * 1) := by
    exact sumN_ext S_cnt
      (fun s => p_cur s * sumN S_cnt (P_mu s))
      (fun s => p_cur s * 1)
      (fun s hs => congrArg (fun x : ℝ => p_cur s * x) (hP s hs))
  have hone :
      sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
    exact sumN_ext S_cnt
      (fun s => p_cur s * 1)
      p_cur
      (fun s _ => mul_one (p_cur s))
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hrow_swap
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := hfactor
      _ = sumN S_cnt (fun s => p_cur s * 1) := hrows
      _ = sumN S_cnt p_cur := hone
      _ = 1 := hp
  refine ⟨?_, ?_, ?_⟩
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  · have h02 := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact Eq.trans h02.1 h02.2
  · exact hmass

end V0225Cert

end
