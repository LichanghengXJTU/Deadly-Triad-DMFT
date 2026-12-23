import DMFTFoundations

noncomputable section

namespace V0150Cert

open DMFTFoundations

theorem v0150_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi mD mtau s_t a_d b_d : ℝ)
    (hspi : sig_pi ≠ 0)
    (hhpos : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2) :
    (-(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) ∧
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    (B2.BSN_E.E_val
        (fun w =>
          (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
          (mtau + s_t * B2.BSN_Z1 w) ^ 2)
        = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2)
          + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) := by
  have hne : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hhpos
  have hsigmu : sig_mu ≠ 0 := by
    intro hs
    rw [hs] at hhpos
    nlinarith [sq_nonneg sig_pi]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hspi, hsigmu]
    ring
  · have hp2all := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hne
    dsimp only at hp2all
    exact hp2all.1
  · have hw := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
    dsimp only at hw
    exact hw.2.2.2.2.2

end V0150Cert
