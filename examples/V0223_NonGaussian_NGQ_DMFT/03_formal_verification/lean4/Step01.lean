import DMFTFoundations

noncomputable section

namespace V0223Cert

open DMFTFoundations

def Step01_gaussRatio (sig_pi sig_mu tau R : ℝ) : ℝ :=
  (sig_mu / sig_pi) *
    (Real.exp (-((R ^ 2) / (2 * sig_pi ^ 2))) *
      Real.exp (((R - tau) ^ 2) / (2 * sig_mu ^ 2)))

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param3)
    (sig_pi sig_mu tau R : ℝ)
    (hE : E.E_val (fun _ => (1 : ℝ)) = 1)
    (h_p : sumN S_cnt p_cur = 1)
    (h_rows : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    ((FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
      (Step01_gaussRatio sig_pi sig_mu tau R =
        (sig_mu / sig_pi) *
          Real.exp (-((R ^ 2) / (2 * sig_pi ^ 2)) +
            ((R - tau) ^ 2) / (2 * sig_mu ^ 2)))) := by
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
              exact (sumN_comm S_cnt S_cnt (fun s sp => p_cur s * P_mu s sp)).symm
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
              apply sumN_ext
              intro i hi
              exact sumN_scale_l S_cnt (p_cur i) (fun sp => P_mu i sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
              apply sumN_ext
              intro i hi
              exact congrArg (fun x : ℝ => p_cur i * x) (h_rows i hi)
      _ = sumN S_cnt p_cur := by
              apply sumN_ext
              intro i hi
              ring
      _ = 1 := h_p
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
    exact eq05_fgf_zero_source_normalization (Omega := Omega) E L N M X_traj
  have hrho :
      Step01_gaussRatio sig_pi sig_mu tau R =
        (sig_mu / sig_pi) *
          Real.exp (-((R ^ 2) / (2 * sig_pi ^ 2)) +
            ((R - tau) ^ 2) / (2 * sig_mu ^ 2)) := by
    unfold Step01_gaussRatio
    have hexp :
        Real.exp (-((R ^ 2) / (2 * sig_pi ^ 2))) *
          Real.exp (((R - tau) ^ 2) / (2 * sig_mu ^ 2))
          = Real.exp (-((R ^ 2) / (2 * sig_pi ^ 2)) +
              ((R - tau) ^ 2) / (2 * sig_mu ^ 2)) := by
      exact (Real.exp_add (-((R ^ 2) / (2 * sig_pi ^ 2)))
        (((R - tau) ^ 2) / (2 * sig_mu ^ 2))).symm
    exact congrArg (fun z : ℝ => (sig_mu / sig_pi) * z) hexp
  exact ⟨hmass, ⟨hfgf, hrho⟩⟩

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0223_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param3)
    (sig_pi sig_mu tau R : ℝ)
    (hE : E.E_val (fun _ => (1 : ℝ)) = 1)
    (h_p : sumN S_cnt p_cur = 1)
    (h_rows : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    ((FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
      (Step01_gaussRatio sig_pi sig_mu tau R =
        (sig_mu / sig_pi) *
          Real.exp (-((R ^ 2) / (2 * sig_pi ^ 2)) +
            ((R - tau) ^ 2) / (2 * sig_mu ^ 2))))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0223Cert
