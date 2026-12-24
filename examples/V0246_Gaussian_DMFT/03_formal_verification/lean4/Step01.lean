import DMFTFoundations
noncomputable section

namespace V0246Cert
open DMFTFoundations

theorem v0246_step01_fgf_and_rho_identity
    {Omega : Type*}
    (E_path : NormExpectation Omega)
    (hE_norm : E_path.E_val (fun _ => (1 : ℝ)) = 1)
    (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi)
    (hsmu : 0 < sig_mu)
    (S_cnt : ℕ)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E_path L N M X_traj zero_sources = (⟨(1 : ℝ), (0 : ℝ)⟩ : ComplexVal) ∧
    E_path.E_val (fun _ => (1 : ℝ)) = 1 ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hFG :
      FGF_Z E_path L N M X_traj zero_sources =
        (⟨(1 : ℝ), (0 : ℝ)⟩ : ComplexVal) :=
    eq05_fgf_zero_source_normalization E_path L N M X_traj
  have hG :=
    eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have hR :
      rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
    Eq.trans hG.1 hG.2
  have hcomm :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
    sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
  have hscale :
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
    apply sumN_ext
    intro s hs
    exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
  have hrow :
      sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) =
        sumN S_cnt (fun s => p_cur s * 1) := by
    apply sumN_ext
    intro s hs
    rw [hP_row s hs]
  have hone :
      sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
    apply sumN_ext
    intro s hs
    ring
  have hK :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := hscale
      _ = sumN S_cnt (fun s => p_cur s * 1) := hrow
      _ = sumN S_cnt p_cur := hone
      _ = 1 := hp_cur
  exact ⟨hFG, hE_norm, hR, hK⟩

end V0246Cert
end
