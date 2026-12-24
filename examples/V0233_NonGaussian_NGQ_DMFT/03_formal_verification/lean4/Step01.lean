import DMFTFoundations

noncomputable section

namespace V0233Cert

open DMFTFoundations

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (hE_norm : E.E_val (fun _ : Omega => (1 : ℝ)) = 1)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s : ℕ, sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sig_pi sig_mu tau R : ℝ) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩) ∧
    ((sig_mu / sig_pi) *
        Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) +
          (R - tau) ^ 2 / (2 * sig_mu ^ 2)) =
      (sig_mu / sig_pi) *
        (Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
          Real.exp ((R - tau) ^ 2 / (2 * sig_mu ^ 2)))) := by
  constructor
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact (sumN_comm S_cnt S_cnt
        (fun s sp => p_cur s * P_mu s sp)).symm
    have hrow :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
      apply sumN_ext
      intro s _
      exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
    have hones :
        sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp))
          = sumN S_cnt (fun s => p_cur s * 1) := by
      apply sumN_ext
      intro s _
      rw [hP s]
    have hcollapse :
        sumN S_cnt (fun s => p_cur s * 1) = sumN S_cnt p_cur := by
      apply sumN_ext
      intro s _
      ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := hrow
      _ = sumN S_cnt (fun s => p_cur s * 1) := hones
      _ = sumN S_cnt p_cur := hcollapse
      _ = 1 := hp
  · constructor
    · exact eq05_fgf_zero_source_normalization E L N M X_traj
    · rw [Real.exp_add]

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0233_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (hE_norm : E.E_val (fun _ : Omega => (1 : ℝ)) = 1)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s : ℕ, sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sig_pi sig_mu tau R : ℝ),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩) ∧
    ((sig_mu / sig_pi) *
        Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) +
          (R - tau) ^ 2 / (2 * sig_mu ^ 2)) =
      (sig_mu / sig_pi) *
        (Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2)) *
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

end V0233Cert
