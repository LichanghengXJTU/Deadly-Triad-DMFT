import DMFTFoundations

noncomputable section

namespace V0248Cert

open DMFTFoundations

theorem v0248_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (tau xi C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · field_simp [show (2 : ℝ) ≠ 0 by norm_num,
                show (32 : ℝ) ≠ 0 by norm_num,
                show (9 : ℝ) ≠ 0 by norm_num,
                show (18 : ℝ) ≠ 0 by norm_num]
    ring
  · have hSumNonneg :
        ∀ (n : ℕ) (f : ℕ → ℝ),
          (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
      intro n f hf
      induction n with
      | zero =>
          change 0 ≤ (0 : ℝ)
          exact le_refl 0
      | succ m ih =>
          have hprev : 0 ≤ sumN m f :=
            ih (by
              intro i hi
              exact hf i (Nat.lt_trans hi (Nat.lt_succ_self m)))
          have hlast : 0 ≤ f m := hf m (Nat.lt_succ_self m)
          change 0 ≤ sumN m f + f m
          exact add_nonneg hprev hlast
    have hg : ∀ q, q < Q → 0 ≤ wq q * C_bound - wq q * rho_q q := by
      intro q hq
      have hw : 0 ≤ wq q := hw_nonneg q hq
      have hr : rho_q q ≤ C_bound := hrho_bound q hq
      have hdiff : 0 ≤ C_bound - rho_q q := sub_nonneg.mpr hr
      have hmul : 0 ≤ wq q * (C_bound - rho_q q) := mul_nonneg hw hdiff
      have heq : wq q * C_bound - wq q * rho_q q =
          wq q * (C_bound - rho_q q) := by ring
      rw [heq]
      exact hmul
    have hdiff_nonneg :
        0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q) :=
      hSumNonneg Q (fun q => wq q * C_bound - wq q * rho_q q) hg
    have hdiff_eq :
        sumN Q (fun q => wq q * C_bound - wq q * rho_q q) =
          sumN Q (fun q => wq q * C_bound) -
            sumN Q (fun q => wq q * rho_q q) :=
      sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
    have hC :
        sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hsum, one_mul]
    rw [hdiff_eq, hC] at hdiff_nonneg
    linarith

end V0248Cert
