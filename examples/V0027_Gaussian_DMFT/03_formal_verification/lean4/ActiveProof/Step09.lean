import DMFTFoundations

noncomputable section

namespace V0027Cert

open DMFTFoundations

theorem v0027_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0)
    (hhne : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    (mD mtau s_t a_d b_d : ℝ) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    ((-(xi ^ 2) / 2 +
          2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 +
          tau ^ 2 / h) ∧
      (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧
        (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25)) ∧
    B2.BSN_E.E_val (fun w =>
      (fun w' => mD + a_d * B2.BSN_Z1 w' + b_d * B2.BSN_Z2 w') w ^ 2 *
        (fun w' => mtau + s_t * B2.BSN_Z1 w') w ^ 2) =
      (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
        4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2 := by
  constructor
  · simpa using
      (eq22_action_exponent_p2_completion_of_squares
        sig_pi sig_mu tau xi hspi hhne)
  · have hWick := eq25_wick_2d_gaussian_moments_1_to_4
        B2 mD mtau s_t a_d b_d
    exact hWick.right.right.right.right.right

end V0027Cert

end
