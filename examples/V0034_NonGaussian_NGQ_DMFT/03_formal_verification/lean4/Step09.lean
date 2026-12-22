import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (xi tau : ℝ) (wq rho_q : ℕ → ℝ) (C_bound : ℝ)
    (hW : sumN Q wq = 1)
    (hEq : ∀ q, q < Q → wq q * rho_q q = wq q * C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2) ∧
      (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  constructor
  · ring
  · have hsum_eq :
        sumN Q (fun q => wq q * rho_q q)
          = sumN Q (fun q => wq q * C_bound) := by
      apply sumN_ext
      intro q hq
      exact hEq q hq
    have hscale :
        sumN Q (fun q => wq q * C_bound)
          = sumN Q wq * C_bound := by
      exact sumN_scale_r Q C_bound wq
    have hsum :
        sumN Q (fun q => wq q * rho_q q) = C_bound := by
      calc
        sumN Q (fun q => wq q * rho_q q)
            = sumN Q (fun q => wq q * C_bound) := hsum_eq
        _ = sumN Q wq * C_bound := hscale
        _ = (1 : ℝ) * C_bound := by rw [hW]
        _ = C_bound := by ring
    exact le_of_eq hsum

end V0034Cert
