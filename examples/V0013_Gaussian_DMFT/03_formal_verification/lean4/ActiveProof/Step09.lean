import DMFTFoundations

noncomputable section

namespace V0013Cert

open DMFTFoundations

theorem v0013_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi muD muT Cdd Cdt Ctt : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    ( -(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h )
    ∧
    ( (muD ^ 2 + Cdd) * (muT ^ 2 + Ctt) + 4 * muD * muT * Cdt + 2 * Cdt ^ 2
        = muD ^ 2 * muT ^ 2 + muD ^ 2 * Ctt + Cdd * muT ^ 2
          + Cdd * Ctt + 4 * muD * muT * Cdt + 2 * Cdt ^ 2 ) := by
  dsimp only
  constructor
  · have h22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    dsimp only at h22
    exact h22.1
  · ring

end V0013Cert
