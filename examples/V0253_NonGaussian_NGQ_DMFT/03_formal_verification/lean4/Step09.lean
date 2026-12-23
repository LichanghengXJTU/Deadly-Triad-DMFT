import DMFTFoundations

noncomputable section

namespace V0253Cert

open DMFTFoundations

theorem v0253_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : Vec) (tau xi C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hrho : ∀ q, q < Q → rho_q q = C_bound) :
    (((1 : ℝ) / 2) * xi ^ 2 - ((25 : ℝ) / 32) * (xi + tau) ^ 2 =
        -((9 : ℝ) / 32) * (xi + ((25 : ℝ) / 9) * tau) ^ 2 +
          ((25 : ℝ) / 18) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · calc
      sumN Q (fun q => wq q * rho_q q) = sumN Q (fun q => wq q * C_bound) := by
        apply sumN_ext Q (fun q => wq q * rho_q q) (fun q => wq q * C_bound)
        intro q hq
        rw [hrho q hq]
      _ = C_bound := by
        rw [sumN_scale_r Q C_bound wq, hsum, one_mul]
      _ ≤ C_bound := le_rfl

end V0253Cert
