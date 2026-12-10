import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step02_dirac_and_kesten_step
    (i_t gamma rho F Delta R sigpi : ℝ) :
    (dirac_eval (i_t + gamma * rho * F)
        (fun x : ℝ => x ^ 2 - (i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2)) = 0) ∧
    ((i_t + gamma * rho * F) ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (((1 : ℝ) * (rho * Delta) - rho * Delta) +
        (F * (rho * Delta * R / sigpi ^ 2) - F * rho * Delta * R / sigpi ^ 2) = 0) := by
  constructor
  · dsimp only [dirac_eval]
    ring
  · constructor
    · ring
    · ring

end V0020Cert
