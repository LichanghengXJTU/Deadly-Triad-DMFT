import DMFTFoundations

noncomputable section

namespace V0231Cert

open DMFTFoundations

theorem v0231_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hgap : 0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q)))
    : ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        (-(9 / 32 : ℝ)) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
          (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hsplit :
        sumN Q (fun q => wq q * (C_bound - rho_q q)) =
          sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      apply sumN_ext
      intro i hi
      ring
    have hminus :
        sumN Q (fun q => wq q * C_bound - wq q * rho_q q) =
          sumN Q (fun q => wq q * C_bound) -
            sumN Q (fun q => wq q * rho_q q) := by
      exact sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
    have hscale :
        sumN Q (fun q => wq q * C_bound) = sumN Q wq * C_bound := by
      exact sumN_scale_r Q C_bound wq
    have hC : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [hscale, hsum]
      ring
    linarith [hgap, hsplit, hminus, hC]

end V0231Cert
