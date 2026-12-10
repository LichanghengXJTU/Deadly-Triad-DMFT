import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step02_dirac_and_kesten_step
    (d q gamma rho Delta Ract sigpi Fcur inext : ℝ)
    (hq : q ≠ 0) (hsigma2 : sigpi ^ 2 ≠ 0) :
    ((d / q) * (rho * Delta) * q * sigpi ^ 2
        + (Fcur * (rho * Delta * Ract / sigpi ^ 2)) * sigpi ^ 2
      = d * (rho * Delta) * sigpi ^ 2 + Fcur * rho * Delta * Ract) ∧
    ((inext + gamma * rho * Fcur) ^ 2
      = inext ^ 2 + 2 * gamma * inext * rho * Fcur + gamma ^ 2 * rho ^ 2 * Fcur ^ 2) := by
  constructor
  · field_simp [hq, hsigma2] <;> ring
  · ring

end V0030Cert

end
