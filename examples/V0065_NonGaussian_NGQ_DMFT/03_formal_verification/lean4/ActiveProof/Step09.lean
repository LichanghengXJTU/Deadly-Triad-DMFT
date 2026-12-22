import DMFTFoundations

noncomputable section

namespace V0065Cert

open DMFTFoundations

theorem v0065_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq tau xi : ℕ → ℝ) (C_bound : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q →
      rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau q) (xi q) ≤ C_bound) :
    (∀ q : ℕ,
      (1 / 2 : ℝ) * (xi q) ^ 2
        - (25 / 32 : ℝ) * (xi q + tau q) ^ 2
      = -(9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2
        + (25 / 18 : ℝ) * (tau q) ^ 2)
    ∧ sumN Q (fun q =>
        wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau q) (xi q)) ≤ C_bound := by
  constructor
  · intro q
    ring_nf
  · let g : ℕ → ℝ := fun q =>
        wq q * (C_bound - rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau q) (xi q))
    have hnonneg : ∀ (n : ℕ) (h : ℕ → ℝ),
        (∀ q, q < n → 0 ≤ h q) → 0 ≤ sumN n h := by
      intro n
      induction n with
      | zero =>
          intro h hh
          unfold sumN
          norm_num
      | succ k ih =>
          intro h hh
          have hk : 0 ≤ sumN k h :=
            ih h (fun q hq => hh q (Nat.lt_succ_of_lt hq))
          have hlast : 0 ≤ h k := hh k (Nat.lt_succ_self k)
          unfold sumN
          linarith
    have hg_nonneg : ∀ q, q < Q → 0 ≤ g q := by
      intro q hq
      have hwq : 0 ≤ wq q := hw_nonneg q hq
      have hdiff : 0 ≤ C_bound - rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau q) (xi q) := by
        have hr := hrho_le q hq
        linarith
      dsimp [g]
      exact mul_nonneg hwq hdiff
    have hsumg : 0 ≤ sumN Q g := hnonneg Q g hg_nonneg
    have hdecomp :
        C_bound - sumN Q (fun q =>
          wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau q) (xi q))
        = sumN Q g := by
      have h_ext :
          sumN Q g = sumN Q (fun q =>
            wq q * C_bound
              - wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau q) (xi q)) := by
        apply sumN_ext
        intro q hq
        dsimp [g]
        ring
      rw [h_ext, sumN_minus, sumN_scale_r, hw_sum]
      ring
    linarith

end V0065Cert
