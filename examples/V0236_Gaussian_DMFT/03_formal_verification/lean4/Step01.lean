import DMFTFoundations

noncomputable section

namespace V0236Cert

open DMFTFoundations

theorem v0236_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (p_cur : Vec) (P_mu : ℕ → Vec)
    (h_spi : 0 < sig_pi) (h_smu : 0 < sig_mu)
    (h_pcur : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) ∧
      ((rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
          rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
       sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have hrho := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi h_spi h_smu
      constructor
      · exact hrho.1
      · constructor
        · exact hrho.2
        · exact Eq.trans hrho.1 hrho.2
    · have hinner : ∀ s, s < S_cnt → sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
        intro s hs
        rw [sumN_scale_l S_cnt (p_cur s) (P_mu s), h_row s hs, mul_one]
      have hcomm :
          sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
            sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
        exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
        _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              exact hinner s hs
        _ = 1 := h_pcur

end V0236Cert

end
