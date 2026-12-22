import DMFTFoundations

noncomputable section

namespace V0107Cert

open DMFTFoundations

theorem v0107_step09_tilted_gaussian_and_wick_moments
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ) :
    B2.BSN_E.E_val (fun w =>
      (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
      (mtau + s_t * B2.BSN_Z1 w) ^ 2)
    =
    (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
      4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2 := by
  have hMix := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    eps m_pi m_mu0 sig_pi sig_mu0 a heps0 heps1 hspi hsmu0
  exact (eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d).2.2.2.2.2

end V0107Cert
