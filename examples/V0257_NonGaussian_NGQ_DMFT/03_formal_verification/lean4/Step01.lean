import DMFTFoundations

noncomputable section

namespace V0257Cert

open DMFTFoundations

-- The zero-source FGF factor is kept separate from the normalized Markov path measure.
theorem Step01_prior
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (h_mass : sumN S_cnt p_cur = 1)
    (h_kernel : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sig_pi sig_mu tau R : ℝ) :
    ((sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
      ((FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
        ((sig_mu / sig_pi) *
            Real.exp (- (R ^ 2) / (2 * sig_pi ^ 2) +
              (R - tau) ^ 2 / (2 * sig_mu ^ 2)) =
          ((sig_mu / sig_pi) *
              Real.exp (- (R ^ 2) / (2 * sig_pi ^ 2))) *
            Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2))))) := by
  apply And.intro
  · calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
              (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s) := by
              apply sumN_ext
              intro s hs
              rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
              rw [h_kernel s hs, mul_one]
      _ = 1 := h_mass
  · apply And.intro
    · exact eq05_fgf_zero_source_normalization E L N M X_traj
    · rw [Real.exp_add]
      rw [mul_assoc]

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0257_ngq_step01_markov_trace_fgf :
  (∀ (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    {Omega : Type} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (h_mass : sumN S_cnt p_cur = 1)
    (h_kernel : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sig_pi sig_mu tau R : ℝ),
      ((sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
      ((FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
        ((sig_mu / sig_pi) *
            Real.exp (- (R ^ 2) / (2 * sig_pi ^ 2) +
              (R - tau) ^ 2 / (2 * sig_mu ^ 2)) =
          ((sig_mu / sig_pi) *
              Real.exp (- (R ^ 2) / (2 * sig_pi ^ 2))) *
            Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2)))))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0257Cert

end
