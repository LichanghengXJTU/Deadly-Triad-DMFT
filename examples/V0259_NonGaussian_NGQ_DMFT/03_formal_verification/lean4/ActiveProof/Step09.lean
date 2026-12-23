import DMFTFoundations

noncomputable section
namespace V0259Cert
open DMFTFoundations

theorem v0259_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ)
    (wq : ℕ → ℝ)
    (tau_q xi_q : ℕ → ℝ)
    (xi tau C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q →
      rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q) ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧
    sumN Q (fun q => wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q))
      ≤ C_bound := by
  constructor
  · ring
  · have hsumN_nonneg : ∀ (n : ℕ) (f : ℕ → ℝ),
        (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
      intro n
      induction n with
      | zero =>
          intro f hnon
          unfold sumN
          norm_num
      | succ k ih =>
          intro f hnon
          unfold sumN
          apply add_nonneg
          · exact ih f (fun i hi => hnon i (Nat.lt_trans hi (Nat.lt_succ_self k)))
          · exact hnon k (Nat.lt_succ_self k)
    have hdiff_term_nonneg : ∀ q, q < Q →
        0 ≤ wq q * (C_bound -
          rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q)) := by
      intro q hq
      exact mul_nonneg (hw_nonneg q hq)
        (sub_nonneg.mpr (hrho q hq))
    have hdiff_sum_nonneg : 0 ≤
        sumN Q (fun q => wq q * (C_bound -
          rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q))) := by
      exact hsumN_nonneg Q
        (fun q => wq q * (C_bound - rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q)))
        hdiff_term_nonneg
    have hsum_diff_eq : sumN Q (fun q => wq q * C_bound -
          wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q))
        = sumN Q (fun q => wq q * (C_bound -
          rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q))) := by
      exact sumN_ext Q (fun q => wq q * C_bound -
          wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q))
        (fun q => wq q * (C_bound -
          rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q)))
        (by intro q hq; ring)
    have hsum_diff_nonneg : 0 ≤ sumN Q (fun q => wq q * C_bound -
          wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q)) := by
      rw [hsum_diff_eq]
      exact hdiff_sum_nonneg
    have hsum_minus_identity :
        sumN Q (fun q => wq q * C_bound -
              wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q)) =
        sumN Q (fun q => wq q * C_bound) -
          sumN Q (fun q => wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q)) :=
      sumN_minus Q (fun q => wq q * C_bound)
        (fun q => wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q))
    have hdiff : 0 ≤ sumN Q (fun q => wq q * C_bound) -
        sumN Q (fun q => wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q)) := by
      rw [← hsum_minus_identity]
      exact hsum_diff_nonneg
    have hsumC : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hsum]
      ring
    linarith

end V0259Cert
