import DMFTFoundations

noncomputable section

namespace V0162Cert

open DMFTFoundations

theorem v0162_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq tau_q xi_q rho_q : ℕ → ℝ) (C_bound xi tau : ℝ)
    (hwsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · field_simp
    ring
  · have hterm_le : ∀ q, q < Q → wq q * rho_q q ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho_bound q hq) (hw_nonneg q hq)
    have hsum_le_aux : ∀ n : ℕ,
        (∀ q, q < n → wq q * rho_q q ≤ wq q * C_bound) →
        sumN n (fun q => wq q * rho_q q) ≤
          sumN n (fun q => wq q * C_bound) := by
      intro n
      induction n with
      | zero =>
          intro h
          simp [sumN]
      | succ n ih =>
          intro h
          simp [sumN]
          exact add_le_add
            (ih (fun q hq => h q (Nat.lt_succ_of_lt hq)))
            (h n (Nat.lt_succ_self n))
    have hsum_le :
        sumN Q (fun q => wq q * rho_q q) ≤
          sumN Q (fun q => wq q * C_bound) :=
      hsum_le_aux Q (fun q hq => hterm_le q hq)
    have hscaled : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hwsum]
      ring
    calc
      sumN Q (fun q => wq q * rho_q q)
          ≤ sumN Q (fun q => wq q * C_bound) := hsum_le
      _ = C_bound := hscaled

end V0162Cert
