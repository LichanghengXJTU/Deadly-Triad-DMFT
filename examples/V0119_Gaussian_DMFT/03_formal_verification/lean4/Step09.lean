import DMFTFoundations

noncomputable section

namespace V0119Cert

open DMFTFoundations

theorem v0119_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (mD mtau s_t a_d b_d : ℝ)
    (heps0 : 0 < (1 : ℝ) / 4) (heps1 : (1 : ℝ) / 4 < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0) :
    B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
                                 (mtau + s_t * B2.BSN_Z1 w) ^ 2) +
      mu_mix_pdf ((1 : ℝ) / 4) m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities ((1 : ℝ) / 4) m_pi m_mu0 sig_pi sig_mu0 a ^ 2) ≤
    ((mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) +
      (1 / (1 - (1 : ℝ) / 4)) * gauss_pdf m_pi sig_pi a := by
  let eps : ℝ := (1 : ℝ) / 4
  let pi_val := gauss_pdf m_pi sig_pi a
  let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
  let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
  let wick_lhs := B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w) ^ 2)
  let wick_rhs := (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2
  have hbound : mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val := by
    have hmixture := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
        eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
    rcases hmixture with ⟨_, _, _, hlast⟩
    rcases hlast with ⟨_, hbound'⟩
    exact hbound'
  have hwick4 : wick_lhs = wick_rhs := by
    have hwick := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
    rcases hwick with ⟨_, _, _, _, _, hlast⟩
    exact hlast
  change wick_lhs + mu_val * (rho_val ^ 2) ≤ wick_rhs + (1 / (1 - eps)) * pi_val
  rw [hwick4]
  exact add_le_add_left hbound wick_rhs

end V0119Cert
