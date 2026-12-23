import DMFTFoundations

noncomputable section

namespace V0191Cert

open DMFTFoundations

theorem v0191_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (tau xi : ℝ)
    (wq rho_q : ℕ → ℝ) (C_bound : ℝ)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · field_simp
    ring
  · have hterm : ∀ q, q < Q → wq q * rho_q q ≤ C_bound * wq q := by
      intro q hq
      have hwc : 0 ≤ wq q := hw_nonneg q hq
      have hρ : rho_q q ≤ C_bound := hrho_le q hq
      calc
        wq q * rho_q q ≤ wq q * C_bound := mul_le_mul_of_nonneg_left hρ hwc
        _ = C_bound * wq q := by ring
    have hpartial : ∀ n, n ≤ Q →
        sumN n (fun q => wq q * rho_q q) ≤ C_bound * sumN n wq := by
      intro n
      induction n with
      | zero =>
          intro hn
          simp [sumN]
      | succ n ih =>
          intro hn
          have hnQ : n ≤ Q := Nat.le_of_succ_le hn
          have hq : n < Q := Nat.lt_of_succ_le hn
          have ih' := ih hnQ
          have hsumstep :
              sumN (n + 1) (fun q => wq q * rho_q q)
                = sumN n (fun q => wq q * rho_q q) + wq n * rho_q n := by
            simp [sumN]
          have hwstep :
              sumN (n + 1) wq = sumN n wq + wq n := by
            simp [sumN]
          rw [hsumstep, hwstep]
          have htermn : wq n * rho_q n ≤ C_bound * wq n := hterm n hq
          calc
            sumN n (fun q => wq q * rho_q q) + wq n * rho_q n
                ≤ C_bound * sumN n wq + C_bound * wq n := by
                    exact add_le_add ih' htermn
            _ = C_bound * (sumN n wq + wq n) := by ring
    have hQ := hpartial Q (le_refl Q)
    rw [hw_sum, mul_one] at hQ
    exact hQ

end V0191Cert
