import DMFTFoundations

noncomputable section

namespace V0208Cert

open DMFTFoundations

theorem v0208_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M B S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (m_pi m_mu sig_pi sig_mu xi tau : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (htau : tau = m_mu - m_pi)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hprob : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_compact_R sig_pi sig_mu tau xi ∧
    rho_compact_R sig_pi sig_mu tau xi =
      rho_expanded_tau_xi sig_pi sig_mu tau xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
  have hEq02 := eq02_v0001_gaussian_importance_ratio
    m_pi m_mu sig_pi sig_mu xi hspi hsmu
  have h1 : rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_compact_R sig_pi sig_mu tau xi := by
    rw [htau]
    exact hEq02.1
  have h2 : rho_compact_R sig_pi sig_mu tau xi =
      rho_expanded_tau_xi sig_pi sig_mu tau xi := by
    rw [htau]
    exact hEq02.2
  have hinner : ∀ s, s < S_cnt →
      sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
    intro s hs
    rw [sumN_scale_l S_cnt (p_cur s) (P_mu s)]
    rw [hrow s hs]
    exact mul_one (p_cur s)
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s) := by
              exact sumN_ext S_cnt
                (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
                (fun s => p_cur s)
                (fun s hs => hinner s hs)
      _ = 1 := hprob
  refine And.intro (eq05_fgf_zero_source_normalization E L N M X_traj) ?_
  exact And.intro h1 (And.intro h2 hmass)

end V0208Cert

end
