import DMFTFoundations

noncomputable section

open DMFTFoundations

namespace V0042Cert

theorem v0042_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mD mT sT aD bD : ℝ) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv := fun w => mD + aD * B2.BSN_Z1 w + bD * B2.BSN_Z2 w
    let T_rv := fun w => mT + sT * B2.BSN_Z1 w
    let vD := aD ^ 2 + bD ^ 2
    let vT := sT ^ 2
    let cDT := aD * sT
    ((-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
      (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
        (mD ^ 2 + vD) * (mT ^ 2 + vT) + 4 * mD * mT * cDT + 2 * cDT ^ 2)) := by
  dsimp only
  constructor
  · exact (eq22_action_exponent_p2_completion_of_squares
      sig_pi sig_mu tau xi hspi hh).1
  · have h25 := eq25_wick_2d_gaussian_moments_1_to_4
      (Omega := Omega) B2 mD mT sT aD bD
    dsimp only at h25
    exact h25.2.2.2.2.2

end V0042Cert
