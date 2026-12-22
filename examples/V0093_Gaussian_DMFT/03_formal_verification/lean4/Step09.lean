import DMFTFoundations

noncomputable section

namespace V0093Cert

open DMFTFoundations

theorem v0093_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps : eps = 1 / 4)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (mD mtau s_t a_d b_d : ℝ) :
    mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) ^ 2 +
      |mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
          rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a -
        gauss_pdf m_pi sig_pi a| +
      |B2.BSN_E.E_val (fun w : Omega =>
          (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
          (mtau + s_t * B2.BSN_Z1 w) ^ 2) -
        ((mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
          4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2)| ≤
      (4 / 3) * gauss_pdf m_pi sig_pi a := by
  subst eps
  let pi_val : ℝ := gauss_pdf m_pi sig_pi a
  let mu_val : ℝ := mu_mix_pdf (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
  let rho_val : ℝ := rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
  let D_rv : Omega → ℝ := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
  let T_rv : Omega → ℝ := fun w => mtau + s_t * B2.BSN_Z1 w
  let vD : ℝ := a_d ^ 2 + b_d ^ 2
  let vT : ℝ := s_t ^ 2
  let cDT : ℝ := a_d * s_t
  let wick_rhs : ℝ := (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2
  change mu_val * rho_val ^ 2 + |mu_val * rho_val - pi_val| +
    |B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) - wick_rhs| ≤ (4 / 3) * pi_val
  have hpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hlt1 : (1 / 4 : ℝ) < 1 := by norm_num
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a hpos hlt1 hspi hsmu0
  dsimp only at h43
  rcases h43 with ⟨hrat, h_rhopos_le, hquarter, h_mu_bound⟩
  rcases h_mu_bound with ⟨h_mu_rho, h_rho_sq_le⟩
  have h_mu_rho_let : mu_val * rho_val = pi_val := by
    dsimp only [mu_val, rho_val, pi_val]
    exact h_mu_rho
  have h_rho_sq_le_let : mu_val * rho_val ^ 2 ≤ (1 / (1 - 1 / 4)) * pi_val := by
    dsimp only [mu_val, rho_val, pi_val]
    exact h_rho_sq_le
  have h_rho_sq_le_43' : mu_val * rho_val ^ 2 ≤ (4 / 3) * pi_val := by
    rw [hquarter] at h_rho_sq_le_let
    exact h_rho_sq_le_let
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
  dsimp only at h25
  rcases h25 with ⟨hED, hET, hEDsq, hEDT, hEDsqT, hEDsqTsq⟩
  have hWick_let :
      B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) = wick_rhs := by
    dsimp only [D_rv, T_rv, vD, vT, cDT, wick_rhs]
    exact hEDsqTsq
  have h_abs_mu_rho : |mu_val * rho_val - pi_val| = 0 := by
    rw [h_mu_rho_let, sub_self]; simp
  have h_abs_wick : |B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) - wick_rhs| = 0 := by
    rw [hWick_let, sub_self]; simp
  rw [h_abs_mu_rho, h_abs_wick]
  simpa using h_rho_sq_le_43'

end V0093Cert
