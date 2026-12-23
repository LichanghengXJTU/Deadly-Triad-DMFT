import DMFTFoundations

noncomputable section

namespace V0258Cert

open DMFTFoundations

theorem v0258_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (C_bound tau xi : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hslack_nonneg :
      0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q))) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · calc
      sumN Q (fun q => wq q * rho_q q)
          = sumN Q
              (fun q => wq q * C_bound - wq q * (C_bound - rho_q q)) := by
              exact sumN_ext Q
                (fun q => wq q * rho_q q)
                (fun q => wq q * C_bound - wq q * (C_bound - rho_q q))
                (by intro q hq; ring)
      _ = sumN Q (fun q => wq q * C_bound)
            - sumN Q (fun q => wq q * (C_bound - rho_q q)) := by
              rw [sumN_minus Q (fun q => wq q * C_bound)
                (fun q => wq q * (C_bound - rho_q q))]
      _ = sumN Q wq * C_bound
            - sumN Q (fun q => wq q * (C_bound - rho_q q)) := by
              rw [sumN_scale_r Q C_bound wq]
      _ = C_bound
            - sumN Q (fun q => wq q * (C_bound - rho_q q)) := by
              rw [hw_sum]
              ring
      _ ≤ C_bound := by
              linarith

end V0258Cert
