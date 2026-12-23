import DMFTFoundations

noncomputable section

namespace V0229Cert

open DMFTFoundations

theorem v0229_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*}
    (P : Param4) (N : ℕ) (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi mD mtau s_t a_d b_d : ℝ)
    (hspi : sig_pi ≠ 0) (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (B2.BSN_E.E_val
        (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
          (mtau + s_t * B2.BSN_Z1 w) ^ 2) =
      (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
        4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) ∧
    (sumN N (fun j => P.p4_w j + P.p4_pi j + P.p4_mu j + P.p4_aux j) =
      sumN N P.p4_w + sumN N P.p4_pi + sumN N P.p4_mu + sumN N P.p4_aux) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    dsimp only at h22
    exact h22.1
  · have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
    dsimp only at h25
    rcases h25 with ⟨_, _, _, _, _, hWick⟩
    exact hWick
  · simpa only [sumN_plus]

end V0229Cert
