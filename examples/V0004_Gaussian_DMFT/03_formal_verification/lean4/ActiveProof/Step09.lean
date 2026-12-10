import DMFTFoundations

noncomputable section

namespace V0004Cert

open DMFTFoundations

theorem v0004_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi mD mtau a_d b_d s_t : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2;
    (-(xi ^ 2) / 2 +
        2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) *
              (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    ((mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2)
        + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2
      = mD ^ 2 * mtau ^ 2 + mD ^ 2 * s_t ^ 2
        + (a_d ^ 2 + b_d ^ 2) * mtau ^ 2
        + (a_d ^ 2 + b_d ^ 2) * s_t ^ 2
        + 4 * mD * mtau * (a_d * s_t)
        + 2 * (a_d * s_t) ^ 2) := by
  dsimp only
  constructor
  · exact (eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh).1
  · ring

end V0004Cert

end
