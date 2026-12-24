import DMFTFoundations

noncomputable section

namespace V0255Cert

open DMFTFoundations

def Step01_zero_param3 : Param3 :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

def Step01_source_factor (N M : ℕ) (J P : Param3) : ℝ :=
  Real.exp (dot N J.p_w P.p_w + dot M J.p_pi P.p_pi + dot M J.p_mu P.p_mu)

def Step01_gauss_rho (sigma_mu sigma_pi tau R : ℝ) : ℝ :=
  (sigma_mu / sigma_pi) *
    Real.exp (-(R ^ 2) / (2 * sigma_pi ^ 2) +
      (R - tau) ^ 2 / (2 * sigma_mu ^ 2))

def Step01_gauss_rho_expanded (sigma_mu sigma_pi tau R : ℝ) : ℝ :=
  (sigma_mu / sigma_pi) *
    Real.exp (((R - tau) ^ 2 * sigma_pi ^ 2 - R ^ 2 * sigma_mu ^ 2) /
      (2 * sigma_mu ^ 2 * sigma_pi ^ 2))

theorem Step01_prior
    {Omega : Type*}
    (E : NormExpectation Omega)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (S_cnt L N M : ℕ)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, sumN S_cnt (fun sp => P_mu s sp) = 1)
    (X_traj : Omega → ℕ → Param3)
    (q_shift : Param3)
    (sigma_mu sigma_pi tau R : ℝ)
    (hsigma_mu : sigma_mu ≠ 0)
    (hsigma_pi : sigma_pi ≠ 0) :
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    (Step01_source_factor N M Step01_zero_param3 q_shift = 1) ∧
    (Step01_gauss_rho sigma_mu sigma_pi tau R =
      Step01_gauss_rho_expanded sigma_mu sigma_pi tau R) := by
  have hmass :
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 := by
    calc
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
          = sumN S_cnt (fun s => sumN S_cnt (fun sp => p_cur s * P_mu s sp)) := by
            exact sumN_comm S_cnt S_cnt (fun sp s => p_cur s * P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * sumN S_cnt (fun sp => P_mu s sp)) := by
            apply sumN_ext
            intro s hs
            exact sumN_scale_l S_cnt (p_cur s) (fun sp => P_mu s sp)
      _ = sumN S_cnt (fun s => p_cur s * 1) := by
            apply sumN_ext
            intro s hs
            rw [hP s]
      _ = sumN S_cnt p_cur := by
            apply sumN_ext
            intro s hs
            rw [mul_one]
      _ = 1 := hp
  have hfgf : FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ :=
    eq05_fgf_zero_source_normalization E L N M X_traj
  have hsrc : Step01_source_factor N M Step01_zero_param3 q_shift = 1 := by
    dsimp only [Step01_source_factor, Step01_zero_param3]
    rw [dot_zero_l N q_shift.p_w, dot_zero_l M q_shift.p_pi, dot_zero_l M q_shift.p_mu]
    have hz : (0 : ℝ) + 0 + 0 = 0 := by ring
    rw [hz, Real.exp_zero]
  have hrho_arg :
      -(R ^ 2) / (2 * sigma_pi ^ 2) +
          (R - tau) ^ 2 / (2 * sigma_mu ^ 2) =
        ((R - tau) ^ 2 * sigma_pi ^ 2 - R ^ 2 * sigma_mu ^ 2) /
          (2 * sigma_mu ^ 2 * sigma_pi ^ 2) := by
    have hsm2 : sigma_mu ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero hsigma_mu hsigma_mu
    have hsp2 : sigma_pi ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero hsigma_pi hsigma_pi
    field_simp [hsigma_mu, hsigma_pi, hsm2, hsp2]
    ring
  have hrho :
      Step01_gauss_rho sigma_mu sigma_pi tau R =
        Step01_gauss_rho_expanded sigma_mu sigma_pi tau R := by
    dsimp only [Step01_gauss_rho, Step01_gauss_rho_expanded]
    rw [hrho_arg]
  exact ⟨hmass, hfgf, hsrc, hrho⟩

-- The original path and exponent identities and the actual Gaussian density quotient.
theorem v0255_ngq_step01_markov_trace_fgf :
  (∀ {Omega : Type}
    (E : NormExpectation Omega)
    (hE_norm : E.E_val (fun _ => (1 : ℝ)) = 1)
    (S_cnt L N M : ℕ)
    (p_cur : ℕ → ℝ)
    (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, sumN S_cnt (fun sp => P_mu s sp) = 1)
    (X_traj : Omega → ℕ → Param3)
    (q_shift : Param3)
    (sigma_mu sigma_pi tau R : ℝ)
    (hsigma_mu : sigma_mu ≠ 0)
    (hsigma_pi : sigma_pi ≠ 0),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    (Step01_source_factor N M Step01_zero_param3 q_shift = 1) ∧
    (Step01_gauss_rho sigma_mu sigma_pi tau R =
      Step01_gauss_rho_expanded sigma_mu sigma_pi tau R)) ∧
  (∀ (mPi mMu sPi sMu xi : ℝ), 0 < sPi → 0 < sMu →
   rho_from_densities mPi mMu sPi sMu (mMu + sMu * xi) =
   rho_compact_R sPi sMu (mMu - mPi) xi ∧
   rho_compact_R sPi sMu (mMu - mPi) xi =
   rho_expanded_tau_xi sPi sMu (mMu - mPi) xi) := by
  constructor
  · exact @Step01_prior
  · intro mPi mMu sPi sMu xi hPi hMu
    exact eq02_v0001_gaussian_importance_ratio mPi mMu sPi sMu xi hPi hMu

end V0255Cert
