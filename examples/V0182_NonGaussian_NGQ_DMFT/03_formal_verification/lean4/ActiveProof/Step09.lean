import DMFTFoundations

noncomputable section

namespace V0182Cert

open DMFTFoundations

theorem v0182_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ)
    (C_bound xi tau : ℝ)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -((9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2) +
        (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · field_simp
    ring
  · have sumN_nonneg : ∀ (n : ℕ) (f : ℕ → ℝ),
        (∀ q, q < n → 0 ≤ f q) → 0 ≤ sumN n f := by
      intro n f
      induction n with
      | zero =>
          intro hf
          simp [sumN]
      | succ m ih =>
          intro hf
          have hfm : 0 ≤ f m := hf m (Nat.lt_succ_self m)
          have hrest : ∀ q, q < m → 0 ≤ f q := by
            intro q hq
            exact hf q (Nat.lt_trans hq (Nat.lt_succ_self m))
          have hsum_m : 0 ≤ sumN m f := ih hrest
          simpa [sumN] using add_nonneg hsum_m hfm
    have hq_nonneg_all : ∀ q, q < Q → 0 ≤ wq q * (C_bound - rho_q q) := by
      intro q hq
      exact mul_nonneg (hw_nonneg q hq) (sub_nonneg.mpr (hrho_bound q hq))
    have hgap_nonneg : 0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q)) := by
      exact sumN_nonneg Q (fun q => wq q * (C_bound - rho_q q)) hq_nonneg_all
    have hgap_eq : sumN Q (fun q => wq q * C_bound - wq q * rho_q q) =
        sumN Q (fun q => wq q * (C_bound - rho_q q)) := by
      apply sumN_ext Q
      intro q hq
      ring
    have hgap_nonneg_diff :
        0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      rw [hgap_eq]
      exact hgap_nonneg
    have hgap_sub :
        0 ≤ sumN Q (fun q => wq q * C_bound) - sumN Q (fun q => wq q * rho_q q) := by
      rw [← sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)]
      exact hgap_nonneg_diff
    have hmass : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hw_sum]
      ring
    rw [hmass] at hgap_sub
    linarith

end V0182Cert
