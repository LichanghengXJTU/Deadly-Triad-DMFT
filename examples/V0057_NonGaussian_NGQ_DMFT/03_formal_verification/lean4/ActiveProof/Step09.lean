import DMFTFoundations

noncomputable section

namespace V0057Cert

open DMFTFoundations

theorem v0057_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (tau xi C_bound : ℝ) (wq rho_q : ℕ → ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · let g : ℕ → ℝ := fun q => wq q * C_bound - wq q * rho_q q
    have hg_nonneg : ∀ q, q < Q → 0 ≤ g q := by
      intro q hq
      dsimp only [g]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hrho_le q hq) (hw_nonneg q hq))
    have hsum_nonneg : 0 ≤ sumN Q g := by
      have h_nonneg : ∀ n : ℕ, (∀ i, i < n → 0 ≤ g i) → 0 ≤ sumN n g := by
        intro n
        induction n with
        | zero =>
            intro h
            simp [sumN]
        | succ k ih =>
            intro h
            have hk : 0 ≤ sumN k g := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
            have hgk : 0 ≤ g k := h k (Nat.lt_succ_self k)
            have hsum_step : 0 ≤ sumN k g + g k := add_nonneg hk hgk
            simpa [sumN, add_comm, add_left_comm, add_assoc] using hsum_step
      exact h_nonneg Q hg_nonneg
    have hminus :
        sumN Q g =
          sumN Q (fun q => wq q * C_bound) -
            sumN Q (fun q => wq q * rho_q q) := by
      dsimp only [g]
      exact sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
    have hA : sumN Q (fun q => wq q * C_bound) = C_bound := by
      calc
        sumN Q (fun q => wq q * C_bound) = sumN Q wq * C_bound := by
          exact sumN_scale_r Q C_bound wq
        _ = 1 * C_bound := by rw [hsum]
        _ = C_bound := by ring
    have hdiff : 0 ≤ C_bound - sumN Q (fun q => wq q * rho_q q) := by
      have hcalc : sumN Q g = C_bound - sumN Q (fun q => wq q * rho_q q) := by
        rw [hminus, hA]
      rw [← hcalc]
      exact hsum_nonneg
    linarith

end V0057Cert
