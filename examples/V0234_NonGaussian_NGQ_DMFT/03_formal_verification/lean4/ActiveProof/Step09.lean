import DMFTFoundations

noncomputable section

namespace V0234Cert

open DMFTFoundations

theorem v0234_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (C_bound xi tau : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = (-(9 / 32 : ℝ)) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hsumN_nonneg :
        ∀ (n : ℕ) (f : ℕ → ℝ), (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
      intro n
      induction n with
      | zero =>
          intro f hf
          have h0 : sumN 0 f = 0 := by
            simp [sumN]
          rw [h0]
      | succ n ih =>
          intro f hf
          have hsplit : sumN (n + 1) f = sumN n f + f n := by
            simp [sumN, Finset.sum_range_succ]
          rw [hsplit]
          apply add_nonneg
          · apply ih
            intro i hi
            exact hf i (Nat.lt_succ_of_lt hi)
          · exact hf n (Nat.lt_succ_self n)
    have hdiff_nonneg :
        0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      apply hsumN_nonneg
      intro q hq
      exact sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (hrho_le q hq) (hw_nonneg q hq))
    have hdiff_eq :
        sumN Q (fun q => wq q * C_bound - wq q * rho_q q)
          = sumN Q (fun q => wq q * C_bound)
            - sumN Q (fun q => wq q * rho_q q) := by
      rw [sumN_minus]
    have hCsum :
        sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hsum, one_mul]
    have hbound_diff :
        0 ≤ C_bound - sumN Q (fun q => wq q * rho_q q) := by
      have hEq :
          sumN Q (fun q => wq q * C_bound - wq q * rho_q q)
            = C_bound - sumN Q (fun q => wq q * rho_q q) := by
        rw [hdiff_eq, hCsum]
      rw [← hEq]
      exact hdiff_nonneg
    linarith

end V0234Cert

end
