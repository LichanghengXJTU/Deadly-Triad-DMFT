import DMFTFoundations

noncomputable section

namespace V0228Cert

open DMFTFoundations

theorem Step01_prior
    {Omega : Type*}
    (S_cnt L N M B : ℕ)
    (E : NormExpectation Omega)
    (p_cur : Vec)
    (P_mu : Mat)
    (X_traj : Omega → ℕ → Param3)
    (sig_mu sig_pi tau R : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_rows : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    ((sig_mu / sig_pi) *
        Real.exp (- R ^ 2 / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2)) =
      (sig_mu / sig_pi) *
        (Real.exp (- R ^ 2 / (2 * sig_pi ^ 2)) *
          Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2)))) := by
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    rw [sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)]
    calc
      sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro s hs
              exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * (1 : ℝ)) := by
              apply sumN_ext
              intro s hs
              rw [hP_rows s hs]
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro s hs
              rw [mul_one]
      _ = 1 := hp_cur
  have hfgf :
      FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
    exact eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho :
      (sig_mu / sig_pi) *
          Real.exp (- R ^ 2 / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2)) =
        (sig_mu / sig_pi) *
          (Real.exp (- R ^ 2 / (2 * sig_pi ^ 2)) *
            Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2))) := by
    rw [Real.exp_add]
  exact ⟨hmass, hfgf, hrho⟩

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0228_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type}
    (S_cnt L N M B : ℕ)
    (E : NormExpectation Omega)
    (p_cur : Vec)
    (P_mu : Mat)
    (X_traj : Omega → ℕ → Param3)
    (sig_mu sig_pi tau R : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_rows : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    ((sig_mu / sig_pi) *
        Real.exp (- R ^ 2 / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2)) =
      (sig_mu / sig_pi) *
        (Real.exp (- R ^ 2 / (2 * sig_pi ^ 2)) *
          Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2))))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0228Cert

end
