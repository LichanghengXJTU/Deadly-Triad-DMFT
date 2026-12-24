import DMFTFoundations

noncomputable section

namespace V0254Cert

open DMFTFoundations

theorem v0254_step01_fgf_and_rho_identity
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1) :
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = (⟨1, 0⟩ : ComplexVal)) ∧
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) ∧
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (∀ (K : ℕ → Param4 → NormExpectation Omega)
       (U : ℕ → Param4 → Omega → Param4) (H : ℕ → Param4 → ℝ),
       (∀ x, H 0 x = 1) →
       (∀ k x, H (k+1) x = (K k x).E_val (fun w => dirac_eval (U k x w) (H k))) →
       ∀ x, H L x = 1) := by
  constructor
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  constructor
  · have hratio := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
    exact hratio.1.trans hratio.2
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (P_mu s)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (P_mu s)
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              rw [hP_row s hs, mul_one]
      _ = 1 := hp_norm
  · intro K U H start step x
    have unit : ∀ k y, H k y = 1 := by
      intro k
      induction k with
      | zero => exact start
      | succ k ih =>
        intro y
        rw [step]
        exact ((K k y).E_ext _ (fun _ => 1) (fun w => ih (U k y w))).trans
          ((K k y).E_const 1)
    exact unit L x

end V0254Cert
