import DMFTFoundations

noncomputable section

namespace V0238Cert

open DMFTFoundations

theorem Step01_prior
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu a R tau sigma_pi sigma_mu rho : ℝ)
    (h_p : sumN S_cnt p_cur = 1)
    (h_P : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hR : R = a - m_pi)
    (htau : tau = m_mu - m_pi)
    (hrho : rho = (sigma_mu / sigma_pi) *
      Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
                ((R - tau) ^ 2) / (2 * sigma_mu ^ 2))) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), (0 : ℝ)⟩) ∧
    (E.E_val (fun _ => (1 : ℝ)) = 1) ∧
    (rho = (sigma_mu / sigma_pi) *
      Real.exp (-((a - m_pi) ^ 2) / (2 * sigma_pi ^ 2) +
                ((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2))) := by
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    have hswap :=
      sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    rw [hswap]
    have hcol :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur := by
      apply sumN_ext
      intro s hs
      dsimp only
      rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp), h_P s hs, mul_one]
    rw [hcol, h_p]
  have hfgf :
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), (0 : ℝ)⟩ := by
    exact eq40_fgf4_zero_source_normalization E L N M D4 X_traj
  have hsub : (a - m_pi) - (m_mu - m_pi) = a - m_mu := by
    ring
  have harg :
      (-(R ^ 2) / (2 * sigma_pi ^ 2) +
        ((R - tau) ^ 2) / (2 * sigma_mu ^ 2)) =
      (-((a - m_pi) ^ 2) / (2 * sigma_pi ^ 2) +
        ((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)) := by
    rw [hR, htau]
    rw [hsub]
  have hrho_expanded :
      rho = (sigma_mu / sigma_pi) *
        Real.exp (-((a - m_pi) ^ 2) / (2 * sigma_pi ^ 2) +
                  ((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)) := by
    calc
      rho = (sigma_mu / sigma_pi) *
          Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
                    ((R - tau) ^ 2) / (2 * sigma_mu ^ 2)) := hrho
      _ = (sigma_mu / sigma_pi) *
          Real.exp (-((a - m_pi) ^ 2) / (2 * sigma_pi ^ 2) +
                    ((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)) := by
        rw [harg]
  refine ⟨hmass, ?_⟩
  refine ⟨hfgf, ?_⟩
  refine ⟨hE_norm, ?_⟩
  exact hrho_expanded

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0238_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type}
    (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu a R tau sigma_pi sigma_mu rho : ℝ)
    (h_p : sumN S_cnt p_cur = 1)
    (h_P : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hR : R = a - m_pi)
    (htau : tau = m_mu - m_pi)
    (hrho : rho = (sigma_mu / sigma_pi) *
      Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
                ((R - tau) ^ 2) / (2 * sigma_mu ^ 2))),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨(1 : ℝ), (0 : ℝ)⟩) ∧
    (E.E_val (fun _ => (1 : ℝ)) = 1) ∧
    (rho = (sigma_mu / sigma_pi) *
      Real.exp (-((a - m_pi) ^ 2) / (2 * sigma_pi ^ 2) +
                ((a - m_mu) ^ 2) / (2 * sigma_mu ^ 2)))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0238Cert
