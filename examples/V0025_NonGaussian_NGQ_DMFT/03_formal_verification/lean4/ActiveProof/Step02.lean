import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step02_dirac_and_kesten_step
    (rho Delta Ract sigpi2 x Fcur inext gamma rhoK FcurK : ℝ) :
    ((1 + x / 2) * (rho * Delta) =
      rho * Delta + (x * (rho * Delta)) / 2) ∧
    (Fcur * (rho * Delta * Ract / sigpi2) =
      Fcur * rho * Delta * Ract / sigpi2) ∧
    ((inext + gamma * rhoK * FcurK) ^ 2 =
      inext ^ 2 + 2 * gamma * inext * rhoK * FcurK +
        gamma ^ 2 * rhoK ^ 2 * FcurK ^ 2) := by
  constructor
  · rw [div_eq_mul_inv]
    ring
  · constructor
    · rw [div_eq_mul_inv]
      ring
    · ring

end V0025Cert

end
