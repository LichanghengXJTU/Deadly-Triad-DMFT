import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ)
    (wq rho_q : ℕ → ℝ)
    (sig_pi sig_mu tau xi C_bound : ℝ)
    (tau_q xi_q : ℕ → ℝ)
    (hsum_w : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_compact : ∀ q, q < Q →
      rho_q q = rho_compact_R sig_pi sig_mu (tau_q q) (xi_q q))
    (hrho_le : ∀ q, q < Q →
      rho_compact_R sig_pi sig_mu (tau_q q) (xi_q q) ≤ C_bound)
    (hsum_nonneg : ∀ f : ℕ → ℝ,
      (∀ q, q < Q → 0 ≤ f q) → 0 ≤ sumN Q f) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have h9 : (9 : ℝ) ≠ 0 := by norm_num
    have h18 : (18 : ℝ) ≠ 0 := by norm_num
    have h32 : (32 : ℝ) ≠ 0 := by norm_num
    field_simp [h2, h9, h18, h32]
    ring
  · have hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound := by
      intro q hq
      rw [hrho_compact q hq]
      exact hrho_le q hq
    let f : ℕ → ℝ := fun q => wq q * (C_bound - rho_q q)
    have hf_nonneg : ∀ q, q < Q → 0 ≤ f q := by
      intro q hq
      dsimp [f]
      exact mul_nonneg (hw_nonneg q hq) (sub_nonneg.mpr (hrho_bound q hq))
    have hsum_f_nonneg : 0 ≤ sumN Q f := hsum_nonneg f hf_nonneg
    have hf_rewrite :
        sumN Q f = sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      refine sumN_ext Q f (fun q => wq q * C_bound - wq q * rho_q q) ?_
      intro q hq
      dsimp [f]
      ring
    have hsplit :
        sumN Q (fun q => wq q * C_bound - wq q * rho_q q)
          = sumN Q (fun q => wq q * C_bound)
            - sumN Q (fun q => wq q * rho_q q) := by
      exact sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
    have hdiff_nonneg :
        0 ≤ sumN Q (fun q => wq q * C_bound)
            - sumN Q (fun q => wq q * rho_q q) := by
      rw [← hsplit, ← hf_rewrite]
      exact hsum_f_nonneg
    have hconst : sumN Q (fun q => wq q * C_bound) = C_bound := by
      calc
        sumN Q (fun q => wq q * C_bound) = sumN Q wq * C_bound :=
          sumN_scale_r Q C_bound wq
        _ = (1 : ℝ) * C_bound := by
          exact congrArg (fun z : ℝ => z * C_bound) hsum_w
        _ = C_bound := one_mul C_bound
    linarith

end V0020Cert
