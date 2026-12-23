import DMFTFoundations

noncomputable section

namespace V0228Cert

open DMFTFoundations

theorem v0228_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (tau xi C_bound : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hslack : 0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q))) :
    (((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
      ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  constructor
  · ring
  · have hC :
        sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r, hw_sum, one_mul]
    have hdiff :
        sumN Q (fun q => wq q * (C_bound - rho_q q))
          = sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      apply sumN_ext
      intro i hi
      ring
    have hS :
        sumN Q (fun q => wq q * (C_bound - rho_q q))
          = C_bound - sumN Q (fun q => wq q * rho_q q) := by
      rw [hdiff, sumN_minus, hC]
    have hnonneg :
        0 ≤ C_bound - sumN Q (fun q => wq q * rho_q q) := by
      rw [← hS]
      exact hslack
    linarith

end V0228Cert
