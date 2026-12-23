import DMFTFoundations

noncomputable section

namespace V0235Cert

open DMFTFoundations

theorem v0235_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ) :
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
           + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    (let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w;
     let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w;
     let vD := a_d ^ 2 + b_d ^ 2;
     let vT := s_t ^ 2;
     let cDT := a_d * s_t;
     B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
       (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2) := by
  constructor
  · have h22all := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
    dsimp only at h22all
    exact h22all.1
  · have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d
    dsimp only at h25 ⊢
    exact h25.2.2.2.2.2

end V0235Cert

end
