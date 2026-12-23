import DMFTFoundations

noncomputable section

namespace V0164Cert

open DMFTFoundations

theorem v0164_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (sig_pi sig_mu tau xi : ℝ)
    (wq xiq : ℕ → ℝ) (C_bound : ℝ)
    (h_sum : sumN Q wq = 1)
    (h_w_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (h_rho_bound : ∀ q, q < Q →
      rho_compact_R sig_pi sig_mu tau (xiq q) ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -((9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2)
        + (25 / 18 : ℝ) * tau ^ 2) ∧
    (sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) ≤ C_bound) := by
  constructor
  · field_simp; ring
  · have h_point : ∀ q, q < Q →
        wq q * rho_compact_R sig_pi sig_mu tau (xiq q) ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (h_rho_bound q hq) (h_w_nonneg q hq)
    have h_sumN_nonneg :
        ∀ (n : ℕ) (f : ℕ → ℝ),
          (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
      intro n
      induction n with
      | zero =>
          intro f hf
          simp [sumN]
      | succ n ih =>
          intro f hf
          have hs : sumN (n + 1) f = sumN n f + f n := by
            simp [sumN]
          rw [hs]
          have h1 : 0 ≤ sumN n f :=
            ih f (fun i hi => hf i (Nat.lt_trans hi (Nat.lt_succ_self n)))
          have h2 : 0 ≤ f n := hf n (Nat.lt_succ_self n)
          exact add_nonneg h1 h2
    have h_diff_nonneg : 0 ≤
        sumN Q (fun q => wq q * C_bound -
          wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) := by
      exact h_sumN_nonneg Q
        (fun q => wq q * C_bound -
          wq q * rho_compact_R sig_pi sig_mu tau (xiq q))
        (by
          intro q hq
          have hp := h_point q hq
          exact sub_nonneg.mpr hp)
    have h_A : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, h_sum]
      ring
    have h_weighted_le :
        sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) ≤ C_bound := by
      have h_minus :
          sumN Q (fun q => wq q * C_bound -
            wq q * rho_compact_R sig_pi sig_mu tau (xiq q))
            = sumN Q (fun q => wq q * C_bound) -
              sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) :=
        sumN_minus Q
          (fun q => wq q * C_bound)
          (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q))
      have h_nonneg_diff :
          0 ≤ sumN Q (fun q => wq q * C_bound) -
            sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) := by
        rw [← h_minus]
        exact h_diff_nonneg
      have h_le_sumA :
          sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) ≤
            sumN Q (fun q => wq q * C_bound) := by
        exact le_of_sub_nonneg h_nonneg_diff
      rw [h_A] at h_le_sumA
      exact h_le_sumA
    exact h_weighted_le

end V0164Cert
