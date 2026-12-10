import DMFTFoundations

noncomputable section

namespace V0002Cert

open DMFTFoundations

theorem v0002_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi Cdd Cdt Ctt mD mtau : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    (-(xi ^ 2) / 2
        + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
          * (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt)
        + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
      = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
        + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2) := by
  constructor
  · have h22 :=
      eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    dsimp only at h22
    simpa using h22.1
  · ring

end V0002Cert

end
