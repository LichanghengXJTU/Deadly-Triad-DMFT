import DMFTFoundations

noncomputable section

namespace V0218Cert

open DMFTFoundations

theorem v0218_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  have hmono : ∀ (n : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro f g hfg
        change (0 : ℝ) ≤ 0
        exact le_rfl
    | succ n ih =>
        intro f g hfg
        change sumN n f + f n ≤ sumN n g + g n
        exact add_le_add
          (ih f g (fun i hi => hfg i (Nat.lt_trans hi (Nat.lt_succ_self n))))
          (hfg n (Nat.lt_succ_self n))
  constructor
  · ring
  · have hterm : ∀ i, i < Q → wq i * rho_q i ≤ wq i * C_bound := by
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrho_le i hi) (hw_nonneg i hi)
    have h1 : sumN Q (fun q => wq q * rho_q q) ≤
        sumN Q (fun q => wq q * C_bound) := hmono Q _ _ hterm
    have h2 : sumN Q (fun q => wq q * C_bound) =
        sumN Q wq * C_bound :=
      sumN_scale_r Q C_bound wq
    have h3 : sumN Q wq * C_bound = C_bound := by
      rw [hsum]
      ring
    exact le_trans h1 (le_of_eq (h2.trans h3))

end V0218Cert

end
