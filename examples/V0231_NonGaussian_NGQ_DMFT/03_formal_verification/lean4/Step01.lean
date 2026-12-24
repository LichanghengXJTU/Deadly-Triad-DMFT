import DMFTFoundations

noncomputable section

namespace V0231Cert

open DMFTFoundations

theorem Step01_prior
    (Omega : Type*) (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sig_pi sig_mu m_pi m_mu a : ℝ) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    ((sig_mu / sig_pi) *
        Real.exp (-((a - m_pi) ^ 2 / (2 * sig_pi ^ 2)) +
          (a - m_mu) ^ 2 / (2 * sig_mu ^ 2)) =
      (sig_mu / sig_pi) *
        Real.exp (-((a - m_pi) ^ 2 / (2 * sig_pi ^ 2)) +
          ((a - m_pi) - (m_mu - m_pi)) ^ 2 / (2 * sig_mu ^ 2))) := by
  constructor
  · have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
      exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    have hsum :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
        sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
      rw [hP_row s hs]
      ring
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hswap
      _ = sumN S_cnt p_cur := hsum
      _ = 1 := hp_sum
  · constructor
    · exact eq05_fgf_zero_source_normalization E L N M X_traj
    · have hsub : (a - m_pi) - (m_mu - m_pi) = a - m_mu := by
        ring
      exact (congrArg
        (fun z : ℝ =>
          (sig_mu / sig_pi) *
            Real.exp (-((a - m_pi) ^ 2 / (2 * sig_pi ^ 2)) +
              z ^ 2 / (2 * sig_mu ^ 2)))
        hsub).symm

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0231_ngq_step01_markov_trace_fgf :
  (∀ (Omega : Type) (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (sig_pi sig_mu m_pi m_mu a : ℝ),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    ((sig_mu / sig_pi) *
        Real.exp (-((a - m_pi) ^ 2 / (2 * sig_pi ^ 2)) +
          (a - m_mu) ^ 2 / (2 * sig_mu ^ 2)) =
      (sig_mu / sig_pi) *
        Real.exp (-((a - m_pi) ^ 2 / (2 * sig_pi ^ 2)) +
          ((a - m_pi) - (m_mu - m_pi)) ^ 2 / (2 * sig_mu ^ 2)))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0231Cert
