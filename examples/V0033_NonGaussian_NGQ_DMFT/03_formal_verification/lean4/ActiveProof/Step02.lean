import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step02_dirac_and_kesten_step
    (Fcur rho Delta Ract sigpi kzero inext gam rhoc : ℝ) :
    (Fcur * (rho * Delta) + kzero * (rho * Delta * Ract / sigpi ^ 2)
      = Fcur * rho * Delta + kzero * rho * Delta * Ract / sigpi ^ 2) ∧
    ((inext + gam * rhoc * Fcur) ^ 2
      = inext ^ 2 + 2 * gam * inext * rhoc * Fcur + gam ^ 2 * rhoc ^ 2 * Fcur ^ 2) := by
  constructor
  · ring
  · ring

end V0033Cert
