import DMFTFoundations

noncomputable section

namespace V0078Cert

open DMFTFoundations

theorem v0078_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (mD mtau s_t a_d b_d : ℝ) :
    mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) ^ 2 +
      B2.BSN_E.E_val
        (fun w =>
          (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
            (mtau + s_t * B2.BSN_Z1 w) ^ 2) ≤
    (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a +
      ((mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
        4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) := by
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
  rcases h43 with ⟨hrat, hrhobound, hquarter, hmu⟩
  rcases hmu with ⟨hmu_pi, hBound⟩
  rcases h25 with ⟨hD, hT, hDT, hD2, hD2T, hWick⟩
  have hBound_direct :
      mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a) ^ 2 ≤
      (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a := by
    exact hBound
  have hWick_direct :
      B2.BSN_E.E_val
        (fun w =>
          (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
            (mtau + s_t * B2.BSN_Z1 w) ^ 2) =
      (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
        4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2 := by
    exact hWick
  rw [hWick_direct]
  linarith [hBound_direct]

end V0078Cert
