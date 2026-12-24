import DMFTFoundations

noncomputable section

namespace V0256Cert

open DMFTFoundations

def Step01_rho (sig_pi sig_mu tau R : ℝ) : ℝ :=
  (sig_mu / sig_pi) *
    Real.exp (- R ^ 2 / (2 * sig_pi ^ 2) + (R - tau) ^ 2 / (2 * sig_mu ^ 2))

theorem Step01_prior
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu tau R : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hcur : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    (Step01_rho sig_pi sig_mu tau R =
      (sig_mu / sig_pi) *
        (Real.exp (- R ^ 2 / (2 * sig_pi ^ 2)) *
          Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have hinner :
        ∀ s, s < S_cnt →
          sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l]
      rw [hrow s hs]
      rw [mul_one]
    have hfold :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt p_cur := by
      exact sumN_ext S_cnt
        (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        p_cur hinner
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt p_cur := hfold
      _ = 1 := hcur
  · exact eq05_fgf_zero_source_normalization (Omega := Omega) E L N M X_traj
  · unfold Step01_rho
    rw [Real.exp_add]

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0256_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type}
    (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu tau R : ℝ)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hcur : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    (Step01_rho sig_pi sig_mu tau R =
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

end V0256Cert
