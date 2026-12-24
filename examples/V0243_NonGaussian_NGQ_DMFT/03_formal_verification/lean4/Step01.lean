import DMFTFoundations

noncomputable section

namespace V0243Cert

open DMFTFoundations

def step01_gauss_kernel (sigma center a : ℝ) : ℝ :=
  (1 / sigma) * Real.exp (-((a - center) ^ 2) / (2 * sigma ^ 2))

def step01_rho (sigma_pi sigma_mu m_pi m_mu a : ℝ) : ℝ :=
  step01_gauss_kernel sigma_pi m_pi a / step01_gauss_kernel sigma_mu m_mu a

theorem Step01_prior
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (R tau sigma_pi sigma_mu m_pi m_mu a : ℝ)
    (hS : 0 < S_cnt)
    (h_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hR : R = a - m_pi)
    (htau : tau = m_mu - m_pi)
    (hspi : sigma_pi ≠ 0)
    (hsmu : sigma_mu ≠ 0) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
    step01_rho sigma_pi sigma_mu m_pi m_mu a =
      (sigma_mu / sigma_pi) *
        Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
          ((R - tau) ^ 2) / (2 * sigma_mu ^ 2)) := by
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    have hswap :
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
          sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) :=
      sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
    rw [hswap]
    have houter :
        sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) =
          sumN S_cnt p_cur := by
      exact sumN_ext S_cnt
        (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp))
        p_cur
        (by
          intro s hs
          dsimp only
          rw [sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)]
          rw [hP_row s hs, mul_one])
    rw [houter, hp_sum]
  have hfgf :
      FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have hrho :
      step01_rho sigma_pi sigma_mu m_pi m_mu a =
        (sigma_mu / sigma_pi) *
          Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
            ((R - tau) ^ 2) / (2 * sigma_mu ^ 2)) := by
    let Epi : ℝ := -(R ^ 2) / (2 * sigma_pi ^ 2)
    let Emu : ℝ := -((R - tau) ^ 2) / (2 * sigma_mu ^ 2)
    have hpi_eq : a - m_pi = R := hR.symm
    have hsub : a - m_mu = R - tau := by
      rw [hR, htau]
      ring
    have hE :
        Epi - Emu =
          -(R ^ 2) / (2 * sigma_pi ^ 2) +
            ((R - tau) ^ 2) / (2 * sigma_mu ^ 2) := by
      dsimp [Epi, Emu]
      ring
    have hexp_pi_ne : Real.exp Epi ≠ 0 := Real.exp_ne_zero Epi
    have hexp_mu_ne : Real.exp Emu ≠ 0 := Real.exp_ne_zero Emu
    have hquot :
        ((1 / sigma_pi) * Real.exp Epi) /
            ((1 / sigma_mu) * Real.exp Emu) =
          (sigma_mu / sigma_pi) * (Real.exp Epi / Real.exp Emu) := by
      field_simp [hspi, hsmu, hexp_pi_ne, hexp_mu_ne] <;> ring
    have hexp_ratio :
        Real.exp Epi / Real.exp Emu = Real.exp (Epi - Emu) :=
      (Real.exp_sub Epi Emu).symm
    unfold step01_rho step01_gauss_kernel
    rw [hpi_eq, hsub]
    change ((1 / sigma_pi) * Real.exp Epi) /
        ((1 / sigma_mu) * Real.exp Emu) =
      (sigma_mu / sigma_pi) *
        Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
          ((R - tau) ^ 2) / (2 * sigma_mu ^ 2))
    rw [hquot, hexp_ratio, hE]
  exact ⟨hmass, hfgf, hrho⟩

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0243_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : Mat)
    (R tau sigma_pi sigma_mu m_pi m_mu a : ℝ)
    (hS : 0 < S_cnt)
    (h_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hR : R = a - m_pi)
    (htau : tau = m_mu - m_pi)
    (hspi : sigma_pi ≠ 0)
    (hsmu : sigma_mu ≠ 0),
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
    step01_rho sigma_pi sigma_mu m_pi m_mu a =
      (sigma_mu / sigma_pi) *
        Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
          ((R - tau) ^ 2) / (2 * sigma_mu ^ 2))) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0243Cert
