import DMFTFoundations

noncomputable section

namespace V0172Cert

open DMFTFoundations

theorem v0172_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (C_bound xi tau : ℝ)
    (hsum : sumN Q wq = 1)
    (hrho : ∀ q, q < Q → rho_q q = C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have h_ext :
        sumN Q (fun q => wq q * rho_q q) =
          sumN Q (fun q => wq q * C_bound) := by
      apply sumN_ext
      intro q hq
      rw [hrho q hq]
    have h_scale :
        sumN Q (fun q => wq q * C_bound) = sumN Q wq * C_bound :=
      sumN_scale_r Q C_bound wq
    have h_eq :
        sumN Q (fun q => wq q * rho_q q) = C_bound := by
      calc
        sumN Q (fun q => wq q * rho_q q)
            = sumN Q (fun q => wq q * C_bound) := h_ext
        _ = sumN Q wq * C_bound := h_scale
        _ = 1 * C_bound := by rw [hsum]
        _ = C_bound := by ring
    exact le_of_eq h_eq

end V0172Cert
