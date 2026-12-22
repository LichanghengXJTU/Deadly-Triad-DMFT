import DMFTFoundations

noncomputable section

namespace V0081Cert

open DMFTFoundations

theorem v0081_step09_tilted_gaussian_and_wick_moments
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ) :
    let pi_val  := gauss_pdf m_pi sig_pi a
    let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
    let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
    let D_rv := fun w : Omega => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv := fun w : Omega => mtau + s_t * B2.BSN_Z1 w
    let vD := a_d ^ 2 + b_d ^ 2
    let vT := s_t ^ 2
    let cDT := a_d * s_t
    (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
      (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2) := by
  dsimp
  constructor
  · have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
        eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
    dsimp at h43
    exact h43.2.2.2
  · have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
    dsimp at h25
    exact h25.2.2.2.2.2

end V0081Cert
