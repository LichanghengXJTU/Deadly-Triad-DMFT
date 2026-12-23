import DMFTFoundations

noncomputable section

namespace V0213Cert

open DMFTFoundations

theorem v0213_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    (mD mtau Cdd Cdt Ctt a_d b_d s_t : ℝ)
    (hCdd : Cdd = a_d ^ 2 + b_d ^ 2)
    (hCdt : Cdt = a_d * s_t)
    (hCtt : Ctt = s_t ^ 2) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
    ((-(xi ^ 2) / 2 +
        2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
      -(h / (2 * sig_pi ^ 2)) *
          (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
     (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
      (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
        4 * mD * mtau * Cdt + 2 * Cdt ^ 2)) := by
  dsimp only
  have h22 :
      (-(xi ^ 2) / 2 +
          2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
          tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
        (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧
          (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25) :=
    eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
  dsimp only at h25
  refine ⟨h22.1, ?_⟩
  have hwick := h25.2.2.2.2.2
  simpa [hCdd, hCdt, hCtt] using hwick

end V0213Cert
