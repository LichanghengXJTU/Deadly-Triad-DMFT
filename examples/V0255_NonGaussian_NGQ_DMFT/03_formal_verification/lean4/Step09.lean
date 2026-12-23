import DMFTFoundations

noncomputable section

namespace V0255Cert

open DMFTFoundations

theorem v0255_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ)
    (tau xi C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hslack :
      0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q))) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
            + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hslack_ext :
        sumN Q (fun q => wq q * (C_bound - rho_q q))
          = sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      apply sumN_ext
      intro q hq
      ring
    have hsplit :
        sumN Q (fun q => wq q * (C_bound - rho_q q))
          = C_bound - sumN Q (fun q => wq q * rho_q q) := by
      rw [hslack_ext,
        sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)]
      rw [sumN_scale_r Q C_bound wq, hsum]
      ring
    rw [hsplit] at hslack
    linarith

end V0255Cert
