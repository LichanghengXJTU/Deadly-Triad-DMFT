import DMFTFoundations

noncomputable section

namespace V0002Cert

open DMFTFoundations

theorem v0002_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : Nat) (X_traj : Omega → Nat → Param3)
    (m_pi m_mu sig_pi sig_mu xi : Real)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : Nat → Real) (P_mu : Nat → Nat → Real)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
      (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) := by
  constructor
  · exact eq05_fgf_zero_source_normalization E L N M X_traj
  constructor
  · have hrho := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact hrho.1.trans hrho.2
  · have hswap :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)
    have hrow :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt p_cur := by
      refine sumN_ext S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) p_cur ?_
      intro s hs
      calc
        sumN S_cnt (fun sp => p_cur s * P_mu s sp)
            = p_cur s * sumN S_cnt (P_mu s) := by
                exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
        _ = p_cur s * 1 := by
                rw [hP s hs]
        _ = p_cur s := by
                ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap.symm
      _ = sumN S_cnt p_cur := hrow
      _ = 1 := hp

end V0002Cert
