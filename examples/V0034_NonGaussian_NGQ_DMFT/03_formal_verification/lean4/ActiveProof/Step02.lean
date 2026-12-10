import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step02_dirac_and_kesten_step
    (Fcur rho Delta Ract sigpi fstar inext gamma rhoc : ℝ) :
    (Fcur * rho * Delta - Fcur * (rho * Delta)
      + fstar * rho * Delta * Ract / sigpi ^ 2
      - fstar * (rho * Delta * Ract / sigpi ^ 2) = 0) ∧
    ((inext + gamma * rhoc * Fcur) ^ 2
      = inext ^ 2 + 2 * gamma * inext * rhoc * Fcur
        + gamma ^ 2 * rhoc ^ 2 * Fcur ^ 2) := by
  constructor
  · ring
  · ring

end V0034Cert
