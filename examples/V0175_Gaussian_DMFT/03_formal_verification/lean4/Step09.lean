import DMFTFoundations

noncomputable section

namespace V0175Cert

open DMFTFoundations

theorem v0175_step09_tilted_gaussian_and_wick_moments
    (Omega : Type*) (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi mD mtau s_t a_d b_d : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv : Omega → ℝ :=
      fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv : Omega → ℝ :=
      fun w => mtau + s_t * B2.BSN_Z1 w
    let C_delta_delta := a_d ^ 2 + b_d ^ 2
    let C_delta_tau := a_d * s_t
    let C_tau_tau := s_t ^ 2
    (-(xi ^ 2) / 2 +
        2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
      -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 +
        tau ^ 2 / h) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
      (mD ^ 2 + C_delta_delta) * (mtau ^ 2 + C_tau_tau) +
        4 * mD * mtau * C_delta_tau + 2 * C_delta_tau ^ 2) := by
  dsimp only
  constructor
  · exact (eq22_action_exponent_p2_completion_of_squares
      sig_pi sig_mu tau xi hspi hh).1
  · have hWick :=
      (eq25_wick_2d_gaussian_moments_1_to_4 (Omega := Omega)
        B2 mD mtau s_t a_d b_d).2.2.2.2.2
    dsimp only at hWick
    exact hWick

end V0175Cert

end
