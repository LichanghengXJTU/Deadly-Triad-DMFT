import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step02_dirac_and_kesten_step
    (Delta Ract sigpi gamma rho Fcur iNext unitBase : ℝ) :
    (((Fcur ^ 1 * (rho * Delta) - Fcur * (rho * Delta)) ^ 2
          + ((unitBase ^ 0) * (rho * Delta * Ract / sigpi ^ 2)
              - 1 * (rho * Delta * Ract / sigpi ^ 2)) ^ 2 = 0) ∧
      (dirac_eval (iNext + gamma * rho * Fcur) (fun F => F ^ 2)
        = iNext ^ 2 + 2 * gamma * iNext * rho * Fcur
            + gamma ^ 2 * rho ^ 2 * Fcur ^ 2)) := by
  constructor
  · rw [pow_one, pow_zero]
    ring
  · dsimp [dirac_eval]
    ring

end V0032Cert
