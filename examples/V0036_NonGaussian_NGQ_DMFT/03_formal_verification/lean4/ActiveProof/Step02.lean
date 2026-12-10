import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step02_dirac_and_kesten_step
    (rho Fcur feta sigpi Ract Delta gamma inext : ℝ) :
    (Fcur * (rho * Delta) - Fcur * (rho * Delta) +
        feta * (rho * Delta * Ract / sigpi ^ 2) -
        feta * (rho * Delta * Ract / sigpi ^ 2) = 0) ∧
    ((inext + gamma * rho * Fcur) ^ 2 =
      inext ^ 2 + 2 * gamma * inext * rho * Fcur +
        gamma ^ 2 * rho ^ 2 * Fcur ^ 2) := by
  constructor
  · ring
  · ring

end V0036Cert
