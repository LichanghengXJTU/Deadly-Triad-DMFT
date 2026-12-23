import DMFTFoundations

noncomputable section

namespace V0166Cert

open DMFTFoundations

theorem v0166_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2 ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  have hsum_nonneg :
      ∀ (n : ℕ) (f : ℕ → ℝ),
        (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
    intro n
    induction n with
    | zero =>
        intro f hf
        simp [sumN]
    | succ n ih =>
        intro f hf
        have hlt : n < n + 1 := Nat.lt_succ_self n
        have hfn : 0 ≤ f n := hf n hlt
        have hrest : 0 ≤ sumN n f :=
          ih f (fun i hi => hf i (Nat.lt_trans hi hlt))
        simp [sumN]
        first
          | exact add_nonneg hfn hrest
          | exact add_nonneg hrest hfn
          | linarith [hfn, hrest]
  constructor
  · ring
  · have hpoint :
        ∀ q, q < Q → 0 ≤ wq q * (C_bound - rho_q q) := by
      intro q hq
      exact mul_nonneg (hw_nonneg q hq) (sub_nonneg.mpr (hrho_le q hq))
    have hsum_nonnegQ :
        0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q)) :=
      hsum_nonneg Q (fun q => wq q * (C_bound - rho_q q)) hpoint
    have hdiff :
        sumN Q (fun q => wq q * (C_bound - rho_q q))
          = C_bound - sumN Q (fun q => wq q * rho_q q) := by
      calc
        sumN Q (fun q => wq q * (C_bound - rho_q q))
            = sumN Q (fun q => C_bound * wq q - wq q * rho_q q) := by
                exact sumN_ext Q
                  (fun q => wq q * (C_bound - rho_q q))
                  (fun q => C_bound * wq q - wq q * rho_q q)
                  (by
                    intro q hq
                    ring)
        _ = sumN Q (fun q => C_bound * wq q)
              - sumN Q (fun q => wq q * rho_q q) := by
                rw [sumN_minus Q
                  (fun q => C_bound * wq q)
                  (fun q => wq q * rho_q q)]
        _ = C_bound * sumN Q wq
              - sumN Q (fun q => wq q * rho_q q) := by
                rw [sumN_scale_l Q C_bound wq]
        _ = C_bound - sumN Q (fun q => wq q * rho_q q) := by
                rw [hw_sum]
                ring
    have hnonneg_diff :
        0 ≤ C_bound - sumN Q (fun q => wq q * rho_q q) := by
      rw [← hdiff]
      exact hsum_nonnegQ
    linarith

end V0166Cert
