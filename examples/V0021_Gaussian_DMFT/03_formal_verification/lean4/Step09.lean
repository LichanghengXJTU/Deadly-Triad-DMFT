import DMFTFoundations

noncomputable section

namespace V0021Cert

open DMFTFoundations

theorem v0021_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0) (hsigmu : sig_mu ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    (mD mtau s_t a_d b_d : ℝ) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
    let vD := a_d ^ 2 + b_d ^ 2
    let vT := s_t ^ 2
    let cDT := a_d * s_t
    (-(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) ∧
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2
          + tau ^ 2 / h) ∧
    (B2.BSN_E.E_val D_rv = mD ∧
     B2.BSN_E.E_val T_rv = mtau ∧
     B2.BSN_E.E_val (fun w => D_rv w ^ 2) = mD ^ 2 + vD ∧
     B2.BSN_E.E_val (fun w => D_rv w * T_rv w) = mD * mtau + cDT ∧
     B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w) =
        (mD ^ 2 + vD) * mtau + 2 * mD * cDT ∧
     B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
        (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    have hsigmu2 : sig_mu ^ 2 ≠ 0 := pow_ne_zero 2 hsigmu
    field_simp [hspi, hspi2, hsigmu, hsigmu2] <;> ring
  · have h22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    exact h22.1
  · have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
    dsimp only at h25
    dsimp only
    rcases h25 with ⟨hD, hT, hDt, hD2, hD2t, hD2t2⟩
    exact ⟨hD, hT, hD2, hDt, hD2t, hD2t2⟩

end V0021Cert
