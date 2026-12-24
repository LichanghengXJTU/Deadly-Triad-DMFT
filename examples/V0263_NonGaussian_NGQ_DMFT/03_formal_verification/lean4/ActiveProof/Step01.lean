import DMFTFoundations

noncomputable section

namespace V0263Cert

open DMFTFoundations

theorem Step01_prior
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu tau R rho : ℝ)
    (hExpNorm : E.E_val (fun _ : Omega => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hrho : rho = (sig_mu / sig_pi) *
      Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) +
        (R - tau) ^ 2 / (2 * sig_mu ^ 2))) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    rho = (sig_mu / sig_pi) *
      (Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
        Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2))) := by
  have hFGF : FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ :=
    eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hMass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
            apply sumN_ext
            intro s hs
            exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt p_cur := by
            apply sumN_ext
            intro s hs
            rw [hP_row s hs]
            ring
      _ = 1 := hp_cur
  have hExpProd :
      Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) +
          (R - tau) ^ 2 / (2 * sig_mu ^ 2))
        = Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
          Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2)) := by
    exact Real.exp_add
      (-(R ^ 2) / (2 * sig_pi ^ 2))
      ((R - tau) ^ 2 / (2 * sig_mu ^ 2))
  have hRho :
      rho = (sig_mu / sig_pi) *
        (Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
          Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2))) := by
    rw [hrho, hExpProd]
  exact ⟨hFGF, hMass, hRho⟩

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0263_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type}
    (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu tau R rho : ℝ)
    (hExpNorm : E.E_val (fun _ : Omega => (1 : ℝ)) = 1)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hrho : rho = (sig_mu / sig_pi) *
      Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) +
        (R - tau) ^ 2 / (2 * sig_mu ^ 2))),
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    rho = (sig_mu / sig_pi) *
      (Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
        Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2)))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0263Cert

end
