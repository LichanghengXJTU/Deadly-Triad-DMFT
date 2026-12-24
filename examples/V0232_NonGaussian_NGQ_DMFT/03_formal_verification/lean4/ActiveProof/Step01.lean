import DMFTFoundations

noncomputable section

namespace V0232Cert

open DMFTFoundations

def Step01_gaussKernel (mean sigma a : ℝ) : ℝ :=
  Real.exp (-((a - mean) ^ 2) / (2 * sigma ^ 2)) / sigma

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (hE_one : E.E_val (fun _ => (1 : ℝ)) = 1)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ)
    (P_mu : Mat)
    (hp_mass : sumN S_cnt p_cur = 1)
    (hP_mass : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (m_pi m_mu a : ℝ)
    (sigma_pi sigma_mu : ℝ)
    (hsigma_pi : sigma_pi ≠ 0)
    (hsigma_mu : sigma_mu ≠ 0) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    (let R : ℝ := a - m_pi;
     let tau : ℝ := m_mu - m_pi;
     Step01_gaussKernel m_pi sigma_pi a / Step01_gaussKernel m_mu sigma_mu a =
       (sigma_mu / sigma_pi) *
         Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
           ((R - tau) ^ 2) / (2 * sigma_mu ^ 2))) := by
  constructor
  · have h_swap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have h_inner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l]
      rw [hP_mass s hs]
      ring
    have h_outer :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      exact h_inner s hs
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := h_swap
      _ = sumN S_cnt p_cur := h_outer
      _ = 1 := hp_mass
  · constructor
    · exact eq05_fgf_zero_source_normalization E L N M X_traj
    · unfold Step01_gaussKernel
      dsimp only
      have h_exp_arg :
          -((a - m_pi) ^ 2) / (2 * sigma_pi ^ 2) +
              (((a - m_pi) - (m_mu - m_pi)) ^ 2) / (2 * sigma_mu ^ 2)
            = (-((a - m_pi) ^ 2) / (2 * sigma_pi ^ 2)) -
              (-((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)) := by
        ring
      rw [h_exp_arg]
      rw [Real.exp_sub]
      have h_exp_mu_ne :
          Real.exp (-((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)) ≠ 0 :=
        ne_of_gt (Real.exp_pos (-((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)))
      have h_den_mu_ne :
          Real.exp (-((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)) / sigma_mu ≠ 0 :=
        div_ne_zero h_exp_mu_ne hsigma_mu
      field_simp [hsigma_pi, hsigma_mu, h_exp_mu_ne, h_den_mu_ne] <;> ring

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0232_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (hE_one : E.E_val (fun _ => (1 : ℝ)) = 1)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ)
    (P_mu : Mat)
    (hp_mass : sumN S_cnt p_cur = 1)
    (hP_mass : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (m_pi m_mu a : ℝ)
    (sigma_pi sigma_mu : ℝ)
    (hsigma_pi : sigma_pi ≠ 0)
    (hsigma_mu : sigma_mu ≠ 0),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    (let R : ℝ := a - m_pi;
     let tau : ℝ := m_mu - m_pi;
     Step01_gaussKernel m_pi sigma_pi a / Step01_gaussKernel m_mu sigma_mu a =
       (sigma_mu / sigma_pi) *
         Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
           ((R - tau) ^ 2) / (2 * sigma_mu ^ 2)))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0232Cert
end
