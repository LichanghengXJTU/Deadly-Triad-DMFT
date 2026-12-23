import DMFTFoundations

noncomputable section

namespace V0177Cert

open DMFTFoundations

theorem v0177_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_upper : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
          (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hmono :
        ∀ (n : ℕ) (f g : ℕ → ℝ),
          (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
      intro n
      induction n with
      | zero =>
          intro f g h
          exact le_of_eq (sumN_ext 0 f g (by
            intro i hi
            omega))
      | succ n ih =>
          intro f g h
          have ih' : sumN n f ≤ sumN n g :=
            ih f g (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
          have hn : f n ≤ g n := h n (Nat.lt_succ_self n)
          simp only [sumN]
          linarith
    have hstep :
        sumN Q (fun q => wq q * rho_q q) ≤
          sumN Q (fun q => wq q * C_bound) := by
      apply hmono Q
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho_upper q hq) (hw_nonneg q hq)
    have hright : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hsum]
      ring
    linarith

end V0177Cert
