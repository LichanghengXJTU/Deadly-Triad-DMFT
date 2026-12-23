import DMFTFoundations

noncomputable section

namespace V0167Cert

open DMFTFoundations

theorem v0167_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hw : sumN Q wq = 1)
    (hwn : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      (-(9 / 32 : ℝ)) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hnonneg :
        ∀ n (f : ℕ → ℝ), (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
      intro n
      induction n with
      | zero =>
          intro f hf
          simp [sumN]
      | succ n ih =>
          intro f hf
          have hprev : 0 ≤ sumN n f :=
            ih f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
          have hfn : 0 ≤ f n := hf n (Nat.lt_succ_self n)
          simp [sumN]
          linarith
    have hdiff_nonneg :
        ∀ q, q < Q → 0 ≤ wq q * C_bound - wq q * rho_q q := by
      intro q hq
      have hsub : 0 ≤ C_bound - rho_q q := sub_nonneg.mpr (hrho q hq)
      have hmul : 0 ≤ wq q * (C_bound - rho_q q) :=
        mul_nonneg (hwn q hq) hsub
      rw [mul_sub] at hmul
      exact hmul
    have hsumdiff :
        0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q) :=
      hnonneg Q (fun q => wq q * C_bound - wq q * rho_q q) hdiff_nonneg
    have hle_weighted :
        sumN Q (fun q => wq q * rho_q q) ≤
          sumN Q (fun q => wq q * C_bound) := by
      have htmp :
          0 ≤ sumN Q (fun q => wq q * C_bound) -
              sumN Q (fun q => wq q * rho_q q) := by
        rw [← sumN_minus Q (fun q => wq q * C_bound)
              (fun q => wq q * rho_q q)]
        exact hsumdiff
      exact sub_nonneg.mp htmp
    have hconst :
        sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hw]
      ring
    rw [hconst] at hle_weighted
    exact hle_weighted

end V0167Cert

end
