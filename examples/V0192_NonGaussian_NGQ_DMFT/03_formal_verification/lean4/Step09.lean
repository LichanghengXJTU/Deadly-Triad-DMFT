import DMFTFoundations

noncomputable section

namespace V0192Cert

open DMFTFoundations

theorem v0192_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ)
    (C_bound xi tau : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hsum_le :
        ∀ (n : ℕ) (w r : ℕ → ℝ) (C : ℝ),
          (∀ q, q < n → 0 ≤ w q) →
          (∀ q, q < n → r q ≤ C) →
          sumN n (fun q => w q * r q) ≤ C * sumN n w := by
      intro n
      induction n with
      | zero =>
          intro w r C hw hr
          simp [sumN]
      | succ n ih =>
          intro w r C hw hr
          have hw_n : 0 ≤ w n := hw n (Nat.lt_succ_self n)
          have hr_n : r n ≤ C := hr n (Nat.lt_succ_self n)
          have hw_prev : ∀ q, q < n → 0 ≤ w q :=
            fun q hq => hw q (Nat.lt_trans hq (Nat.lt_succ_self n))
          have hr_prev : ∀ q, q < n → r q ≤ C :=
            fun q hq => hr q (Nat.lt_trans hq (Nat.lt_succ_self n))
          have ih' := ih w r C hw_prev hr_prev
          have hmul : w n * r n ≤ w n * C :=
            mul_le_mul_of_nonneg_left hr_n hw_n
          calc
            sumN (n + 1) (fun q => w q * r q)
                = sumN n (fun q => w q * r q) + w n * r n := by
                    simp [sumN, add_comm]
            _ ≤ C * sumN n w + w n * C := add_le_add ih' hmul
            _ = C * (sumN n w + w n) := by ring
            _ = C * sumN (n + 1) w := by
                    simp [sumN, add_comm]
    have hweighted :=
      hsum_le Q wq rho_q C_bound hw_nonneg hrho_bound
    calc
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound * sumN Q wq := hweighted
      _ = C_bound := by rw [hsum, mul_one]

end V0192Cert
