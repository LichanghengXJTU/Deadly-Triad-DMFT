import DMFTFoundations

noncomputable section

namespace V0058Cert

open DMFTFoundations

theorem v0058_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ)
    (wq rho_q : ℕ → ℝ)
    (xi tau C_bound : ℝ)
    (hsumw : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_point : ∀ q, q < Q → rho_q q ≤ C_bound)
    (hsum_nonneg : ∀ f : ℕ → ℝ, (∀ q, q < Q → 0 ≤ f q) → 0 ≤ sumN Q f) :
    (((1 : ℝ) / 2) * xi ^ 2 - ((25 : ℝ) / 32) * (xi + tau) ^ 2 =
      -((9 : ℝ) / 32) * (xi + ((25 : ℝ) / 9) * tau) ^ 2 +
        ((25 : ℝ) / 18) * tau ^ 2) ∧
    (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  constructor
  · ring
  · have hterm : ∀ q, q < Q → wq q * rho_q q ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho_point q hq) (hw_nonneg q hq)
    have hdiff_nonneg :
        0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      apply hsum_nonneg
      intro q hq
      exact sub_nonneg.mpr (hterm q hq)
    have hdiff_eq :
        sumN Q (fun q => wq q * C_bound - wq q * rho_q q) =
          sumN Q (fun q => wq q * C_bound) -
            sumN Q (fun q => wq q * rho_q q) := by
      exact sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
    have hsumC : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hsumw]
      ring
    rw [hdiff_eq, hsumC] at hdiff_nonneg
    linarith

end V0058Cert
