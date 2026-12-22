import DMFTFoundations

noncomputable section

namespace V0047Cert

open DMFTFoundations

theorem v0047_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi : ℝ)
    (mD mtau a_d b_d s_t : ℝ)
    (hspi : sig_pi ≠ 0)
    (hsigmu : sig_mu ≠ 0)
    (hhpos : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
    let Cdd := a_d ^ 2 + b_d ^ 2
    let Cdt := a_d * s_t
    let Ctt := s_t ^ 2
    (-(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(1 / 2 : ℝ) * (sig_mu / sig_pi) ^ 2 * (xi + tau / sig_mu) ^ 2) ∧
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2)
        = (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hspi2 : sig_pi ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero hspi hspi
    have hsigmu2 : sig_mu ^ 2 ≠ 0 := by
      rw [pow_two]
      exact mul_ne_zero hsigmu hsigmu
    field_simp [hspi, hsigmu, hspi2, hsigmu2] <;> ring
  · have hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hhpos
    have h22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    exact h22.1
  · have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
    exact h25.2.2.2.2.2

end V0047Cert

end
