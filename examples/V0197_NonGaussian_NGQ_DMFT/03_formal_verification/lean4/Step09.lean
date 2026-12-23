import DMFTFoundations

noncomputable section

namespace V0197Cert

open DMFTFoundations

theorem v0197_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq : ℕ → ℝ) (xi_q : ℕ → ℝ) (tau xi C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q →
      rho_compact_R (4 / 5 : ℝ) (1 : ℝ) tau (xi_q q) ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
          (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q *
        rho_compact_R (4 / 5 : ℝ) (1 : ℝ) tau (xi_q q)) ≤ C_bound := by
  have h_completion :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
          (25 / 18 : ℝ) * tau ^ 2 := by
    ring
  refine ⟨h_completion, ?_⟩
  let rhoq : ℕ → ℝ := fun q =>
    rho_compact_R (4 / 5 : ℝ) (1 : ℝ) tau (xi_q q)
  have hsum_nonneg : ∀ (k : ℕ) (g : ℕ → ℝ),
      (∀ i, i < k → 0 ≤ g i) → 0 ≤ sumN k g := by
    intro k
    induction k with
    | zero =>
        intro g hg
        simpa only [sumN] using (le_rfl : (0 : ℝ) ≤ 0)
    | succ k ih =>
        intro g hg
        have h1 : 0 ≤ sumN k g :=
          ih g (fun i hi => hg i (Nat.lt_succ_of_lt hi))
        have h2 : 0 ≤ g k := hg k (Nat.lt_succ_self k)
        simp only [sumN]
        linarith
  have hdiff_nonneg :
      0 ≤ sumN Q (fun q => wq q * (C_bound - rhoq q)) := by
    exact hsum_nonneg Q (fun q => wq q * (C_bound - rhoq q))
      (fun q hq => mul_nonneg (hw_nonneg q hq)
        (sub_nonneg.mpr (by simpa only [rhoq] using hrho_le q hq)))
  have hdiff_eq :
      sumN Q (fun q => wq q * (C_bound - rhoq q)) =
        C_bound - sumN Q (fun q => wq q * rhoq q) := by
    calc
      sumN Q (fun q => wq q * (C_bound - rhoq q))
          = sumN Q (fun q => C_bound * wq q - wq q * rhoq q) := by
              apply sumN_ext
              intro q hq
              ring
      _ = sumN Q (fun q => C_bound * wq q) -
            sumN Q (fun q => wq q * rhoq q) := by
              rw [sumN_minus]
      _ = C_bound * sumN Q wq -
            sumN Q (fun q => wq q * rhoq q) := by
              rw [sumN_scale_l]
      _ = C_bound - sumN Q (fun q => wq q * rhoq q) := by
              rw [hsum, mul_one]
  have hcore : sumN Q (fun q => wq q * rhoq q) ≤ C_bound := by
    have hnonneg_diff :
        0 ≤ C_bound - sumN Q (fun q => wq q * rhoq q) := by
      rw [← hdiff_eq]
      exact hdiff_nonneg
    linarith
  simpa only [rhoq] using hcore

end V0197Cert
