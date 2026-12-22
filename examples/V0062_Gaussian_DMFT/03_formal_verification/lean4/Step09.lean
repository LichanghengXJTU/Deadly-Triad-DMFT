import DMFTFoundations

noncomputable section

namespace V0062Cert

open DMFTFoundations

theorem v0062_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0)
    (hsmu : sig_mu ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ) :
    (-(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) ∧
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
          tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    (B2.BSN_E.E_val
        (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) *
          (mtau + s_t * B2.BSN_Z1 w)) =
      mD * mtau + a_d * s_t) ∧
    (B2.BSN_E.E_val
        (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
          (mtau + s_t * B2.BSN_Z1 w) ^ 2) =
      (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
        4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) := by
  have hp1 :
      -(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2 := by
    have hspi_sq : sig_pi ^ 2 ≠ 0 := pow_ne_zero (2 : ℕ) hspi
    field_simp [hspi, hsmu, hspi_sq]
    ring
  have hp2 :
      -(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
          tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by
    have hEq22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    rcases hEq22 with ⟨hp2_pre, _⟩
    simpa using hp2_pre
  have hWick := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
  rcases hWick with ⟨hD1, hT1, hDT, hD2, hD2T, hD2T2⟩
  exact ⟨hp1, hp2, by simpa using hDT, by simpa using hD2T2⟩

end V0062Cert
