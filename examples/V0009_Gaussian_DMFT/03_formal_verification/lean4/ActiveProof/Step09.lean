import DMFTFoundations

noncomputable section
namespace V0009Cert
open DMFTFoundations

theorem v0009_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi mD mtau Cdd Cdt Ctt a_d b_d s_t : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    (hCdd : Cdd = a_d ^ 2 + b_d ^ 2)
    (hCtt : Ctt = s_t ^ 2)
    (hCdt : Cdt = a_d * s_t) :
    (-(xi ^ 2) / 2 +
          2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
          tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
      ((mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
          4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2 =
        (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
          4 * mD * mtau * Cdt + 2 * Cdt ^ 2) := by
  constructor
  · have hmain := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    dsimp only at hmain
    exact hmain.1
  · rw [hCdd, hCtt, hCdt]

end V0009Cert
end
