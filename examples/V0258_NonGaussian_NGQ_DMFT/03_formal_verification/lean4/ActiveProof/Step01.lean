import DMFTFoundations

noncomputable section

namespace V0258Cert

open DMFTFoundations

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hp_norm : sumN S_cnt p_cur = 1)
    (sig_pi sig_mu tau R : ℝ)
    (hpi : sig_pi ≠ 0) (hmu : sig_mu ≠ 0) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    (sig_mu / sig_pi) *
      Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2))
    =
    (sig_mu / sig_pi) *
      Real.exp (R ^ 2 * (1 / (2 * sig_mu ^ 2) - 1 / (2 * sig_pi ^ 2))
        - R * tau / sig_mu ^ 2 + tau ^ 2 / (2 * sig_mu ^ 2)) := by
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
              apply sumN_ext
              intro s hs
              rw [sumN_scale_l]
              rw [hP_row s hs]
      _ = sumN S_cnt p_cur * 1 := by
              rw [sumN_scale_r]
      _ = 1 := by
              rw [hp_norm]
              norm_num
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hpi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi
  have hmu2 : sig_mu ^ 2 ≠ 0 := pow_ne_zero 2 hmu
  have hden_pi : (2 : ℝ) * sig_pi ^ 2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) hpi2
  have hden_mu : (2 : ℝ) * sig_mu ^ 2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) hmu2
  have hexp :
      -(R ^ 2) / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2)
      = R ^ 2 * (1 / (2 * sig_mu ^ 2) - 1 / (2 * sig_pi ^ 2))
        - R * tau / sig_mu ^ 2 + tau ^ 2 / (2 * sig_mu ^ 2) := by
    field_simp [hpi2, hmu2, hden_pi, hden_mu]
    ring
  have hratio :
      (sig_mu / sig_pi) *
        Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2))
      =
      (sig_mu / sig_pi) *
        Real.exp (R ^ 2 * (1 / (2 * sig_mu ^ 2) - 1 / (2 * sig_pi ^ 2))
          - R * tau / sig_mu ^ 2 + tau ^ 2 / (2 * sig_mu ^ 2)) := by
    rw [hexp]
  exact ⟨hmass, ⟨hfgf, hratio⟩⟩

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0258_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hp_norm : sumN S_cnt p_cur = 1)
    (sig_pi sig_mu tau R : ℝ)
    (hpi : sig_pi ≠ 0) (hmu : sig_mu ≠ 0),
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    (sig_mu / sig_pi) *
      Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2))
    =
    (sig_mu / sig_pi) *
      Real.exp (R ^ 2 * (1 / (2 * sig_mu ^ 2) - 1 / (2 * sig_pi ^ 2))
        - R * tau / sig_mu ^ 2 + tau ^ 2 / (2 * sig_mu ^ 2))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0258Cert
