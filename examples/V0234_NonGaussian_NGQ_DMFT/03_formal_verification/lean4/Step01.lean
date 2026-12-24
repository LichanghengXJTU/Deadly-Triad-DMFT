import DMFTFoundations

noncomputable section

namespace V0234Cert

open DMFTFoundations

def step01_rhoD (sig_pi sig_mu R tau : ℝ) : ℝ :=
  (sig_mu / sig_pi) *
    Real.exp (-(R ^ 2) / (2 * sig_pi ^ 2) +
      (R - tau) ^ 2 / (2 * sig_mu ^ 2))

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu m_mu m_pi a : ℝ)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    step01_rhoD sig_pi sig_mu (a - m_pi) (m_mu - m_pi) =
      (sig_mu / sig_pi) *
        (Real.exp (-((a - m_pi) ^ 2) / (2 * sig_pi ^ 2)) *
         Real.exp (((a - m_mu) ^ 2) / (2 * sig_mu ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  · have hcomm :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
      sumN_comm S_cnt S_cnt (fun i j => p_cur j * P_mu j i)
    have hinner : ∀ s, s < S_cnt →
        sumN S_cnt (fun sp => p_cur s * P_mu s sp) = p_cur s := by
      intro s hs
      rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
      rw [hP_row s hs]
      rw [mul_one]
    have hstep :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      exact hinner s hs
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := hcomm
      _ = sumN S_cnt p_cur := hstep
      _ = 1 := hp_norm
  · unfold step01_rhoD
    rw [show (a - m_pi) - (m_mu - m_pi) = a - m_mu by ring]
    rw [Real.exp_add]

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0234_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (sig_pi sig_mu m_mu m_pi a : ℝ)
    (hp_norm : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩ ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    step01_rhoD sig_pi sig_mu (a - m_pi) (m_mu - m_pi) =
      (sig_mu / sig_pi) *
        (Real.exp (-((a - m_pi) ^ 2) / (2 * sig_pi ^ 2)) *
         Real.exp (((a - m_mu) ^ 2) / (2 * sig_mu ^ 2)))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0234Cert
