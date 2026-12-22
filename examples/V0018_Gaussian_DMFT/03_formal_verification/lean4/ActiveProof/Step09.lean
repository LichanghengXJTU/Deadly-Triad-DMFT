import DMFTFoundations

noncomputable section

namespace V0018Cert

open DMFTFoundations

theorem v0018_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mDe mTe sT aD bD : ℝ) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv := fun w => mDe + aD * B2.BSN_Z1 w + bD * B2.BSN_Z2 w
    let T_rv := fun w => mTe + sT * B2.BSN_Z1 w
    let vD := aD ^ 2 + bD ^ 2
    let vT := sT ^ 2
    let cDT := aD * sT
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2)
      = (mDe ^ 2 + vD) * (mTe ^ 2 + vT) + 4 * mDe * mTe * cDT + 2 * cDT ^ 2) := by
  have h22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mDe mTe sT aD bD
  dsimp only
  constructor
  · exact h22.1
  · exact h25.2.2.2.2.2

end V0018Cert
