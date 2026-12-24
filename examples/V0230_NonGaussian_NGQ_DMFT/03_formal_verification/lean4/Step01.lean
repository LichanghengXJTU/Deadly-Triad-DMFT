import DMFTFoundations

noncomputable section

namespace V0230Cert

open DMFTFoundations

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (hE : E.E_val (fun _ => (1 : ℝ)) = 1)
    (L N M B S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s : ℕ, sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sigma_mu sigma_pi tau xi : ℝ)
    (hsigma_mu : sigma_mu ≠ 0) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)
    ∧ (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩)
    ∧ ((sigma_mu / sigma_pi) *
          Real.exp (-((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
                    + ((tau + sigma_mu * xi - tau) ^ 2) / (2 * sigma_mu ^ 2))
       = (sigma_mu / sigma_pi) *
          Real.exp (-((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
                    + xi ^ 2 / 2)) := by
  constructor
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * (1 : ℝ)) := by
              apply sumN_ext
              intro s hs
              rw [hP s]
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              exact mul_one (p_cur s)
      _ = 1 := hp
  · constructor
    · exact eq05_fgf_zero_source_normalization E L N M X_traj
    · have hsub : tau + sigma_mu * xi - tau = sigma_mu * xi := by
        ring
      have hmu2 : sigma_mu ^ 2 ≠ (0 : ℝ) := pow_ne_zero 2 hsigma_mu
      have hden : (2 : ℝ) * sigma_mu ^ 2 ≠ 0 := by
        exact mul_ne_zero (by norm_num) hmu2
      have hterm : ((sigma_mu * xi) ^ 2) / (2 * sigma_mu ^ 2) = xi ^ 2 / 2 := by
        field_simp [hden] <;> ring
      have hexp :
          -((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
            + ((tau + sigma_mu * xi - tau) ^ 2) / (2 * sigma_mu ^ 2)
          = -((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
            + xi ^ 2 / 2 := by
        rw [hsub, hterm]
      rw [hexp]

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0230_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (hE : E.E_val (fun _ => (1 : ℝ)) = 1)
    (L N M B S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s : ℕ, sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sigma_mu sigma_pi tau xi : ℝ)
    (hsigma_mu : sigma_mu ≠ 0),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1)
    ∧ (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩)
    ∧ ((sigma_mu / sigma_pi) *
          Real.exp (-((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
                    + ((tau + sigma_mu * xi - tau) ^ 2) / (2 * sigma_mu ^ 2))
       = (sigma_mu / sigma_pi) *
          Real.exp (-((tau + sigma_mu * xi) ^ 2) / (2 * sigma_pi ^ 2)
                    + xi ^ 2 / 2))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0230Cert

end
