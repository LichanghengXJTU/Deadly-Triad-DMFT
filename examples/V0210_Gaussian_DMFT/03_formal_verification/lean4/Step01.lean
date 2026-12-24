import DMFTFoundations

noncomputable section

namespace V0210Cert

open DMFTFoundations

theorem v0210_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : Vec) (P_mu : Mat)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hE : E.E_val (fun _ : Omega => (1 : ℝ)) = 1)
    (hprob : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt
      (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · constructor
    · have hratio :
          rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
            rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi ∧
          rho_compact_R sig_pi sig_mu (m_mu - m_pi) xi =
            rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi :=
        eq02_v0001_gaussian_importance_ratio
          m_pi m_mu sig_pi sig_mu xi hspi hsmu
      exact hratio.1.trans hratio.2
    · calc
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
            = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
                sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
        _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) :=
              sumN_ext S_cnt
                (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
                (fun s => p_cur s * sumN S_cnt (P_mu s))
                (by
                  intro i hi
                  exact sumN_scale_l S_cnt (p_cur i) (P_mu i))
        _ = sumN S_cnt p_cur :=
              sumN_ext S_cnt
                (fun s => p_cur s * sumN S_cnt (P_mu s))
                p_cur
                (by
                  intro i hi
                  change p_cur i * sumN S_cnt (P_mu i) = p_cur i
                  rw [hrow i hi, mul_one])
        _ = 1 := hprob

end V0210Cert
