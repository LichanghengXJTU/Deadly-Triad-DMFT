import DMFTFoundations

noncomputable section

namespace V0253Cert

open DMFTFoundations

theorem v0253_ngq_step01_markov_trace_fgf
    (m_pi m_mu sig_pi sig_mu xi : ℝ) (hpi : 0 < sig_pi) (hmu : 0 < sig_mu)
    {Omega : Type*} (E_path : NormExpectation Omega)
    (S_cnt L N M : ℕ) (p_cur : Vec) (P_mu : Mat)
    (X_traj : Omega → ℕ → Param3)
    (h_path_norm : E_path.E_val (fun _ => (1 : ℝ)) = 1)
    (h_p_mass : sumN S_cnt p_cur = 1)
    (h_kernel_row : ∀ s, sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
      FGF_Z E_path L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
      (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
       = rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
       rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi
       = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
              sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
            apply sumN_ext
            intro s _
            exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
            apply sumN_ext
            intro s _
            rw [h_kernel_row s]
      _ = sumN S_cnt p_cur := by
            apply sumN_ext
            intro s _
            ring
      _ = 1 := h_p_mass
  · constructor
    · exact eq05_fgf_zero_source_normalization E_path L N M X_traj
    · exact eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hpi hmu

end V0253Cert
