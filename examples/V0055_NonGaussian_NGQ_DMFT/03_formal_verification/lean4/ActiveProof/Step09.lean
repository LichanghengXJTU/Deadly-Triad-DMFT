import DMFTFoundations

noncomputable section

namespace V0055Cert

open DMFTFoundations

theorem v0055_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ)
    (wq xi tau : ℕ → ℝ)
    (xi0 tau0 C_bound : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_bound : ∀ q, q < Q →
      rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q) ≤ C_bound) :
    ((1 / 2 : ℝ) * xi0 ^ 2 - (25 / 32 : ℝ) * (xi0 + tau0) ^ 2 =
      -(9 / 32 : ℝ) * (xi0 + (25 / 9 : ℝ) * tau0) ^ 2 +
        (25 / 18 : ℝ) * tau0 ^ 2) ∧
    sumN Q (fun q =>
      wq q * rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q)) ≤ C_bound := by
  constructor
  · ring
  · have hsum_nonneg :
        ∀ (n : ℕ) (g : ℕ → ℝ),
          (∀ i, i < n → 0 ≤ g i) → 0 ≤ sumN n g := by
      intro n
      induction n with
      | zero =>
          intro g hg
          simp [sumN]
      | succ n ih =>
          intro g hg
          have hstep : sumN (Nat.succ n) g = sumN n g + g n := by
            simp [sumN]
          rw [hstep]
          exact add_nonneg (ih g (fun i hi => hg i (Nat.lt_trans hi (Nat.lt_succ_self n)))) (hg n (Nat.lt_succ_self n))
    have hpoint : ∀ q, q < Q →
        0 ≤ wq q * (C_bound - rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q)) := by
      intro q hq
      exact mul_nonneg (hw_nonneg q hq) (sub_nonneg.mpr (hrho_bound q hq))
    have hnn : 0 ≤ sumN Q (fun q =>
        wq q * (C_bound - rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q))) :=
      hsum_nonneg Q
        (fun q => wq q * (C_bound - rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q)))
        hpoint
    have hdiff :
        sumN Q (fun q =>
          wq q * (C_bound - rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q))) =
          C_bound - sumN Q (fun q =>
            wq q * rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q)) := by
      have hsub :
          sumN Q (fun q =>
            wq q * (C_bound - rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q))) =
            sumN Q (fun q => wq q * C_bound) -
              sumN Q (fun q =>
                wq q * rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q)) := by
        rw [← sumN_minus Q (fun q => wq q * C_bound)
              (fun q => wq q * rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q))]
        apply sumN_ext
        intro i hi
        ring
      have hscale :
          sumN Q (fun q => wq q * C_bound) = C_bound * sumN Q wq := by
        rw [sumN_scale_r Q C_bound wq]
        ring
      rw [hsub, hscale, hw_sum]
      ring
    have hle :
        sumN Q (fun q =>
          wq q * rho_compact_R (4 / 5 : ℝ) 1 (tau q) (xi q)) ≤ C_bound := by
      linarith
    exact hle

end V0055Cert
