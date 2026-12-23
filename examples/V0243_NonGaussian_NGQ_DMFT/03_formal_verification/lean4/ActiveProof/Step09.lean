import DMFTFoundations

noncomputable section

namespace V0243Cert

open DMFTFoundations

theorem v0243_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hQ : 0 < Q) (hsum : sumN Q wq = 1)
    (hrho : ∀ q, q < Q → rho_q q = C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -(9 / 32 : ℝ) * (xi + ((25 : ℝ) / 9) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · field_simp
    ring
  · have h1 : sumN Q (fun q => wq q * rho_q q)
        = sumN Q (fun q => wq q * C_bound) := by
      exact sumN_ext Q (fun q => wq q * rho_q q)
        (fun q => wq q * C_bound)
        (fun i hi => by
          change wq i * rho_q i = wq i * C_bound
          rw [hrho i hi])
    calc
      sumN Q (fun q => wq q * rho_q q)
          = sumN Q (fun q => wq q * C_bound) := by exact h1
      _ = sumN Q wq * C_bound := by
          rw [sumN_scale_r Q C_bound wq]
      _ = C_bound := by
          rw [hsum]
          ring
      _ ≤ C_bound := le_rfl

end V0243Cert
