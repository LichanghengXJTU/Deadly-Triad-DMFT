import DMFTFoundations

noncomputable section

namespace V0050Cert

open DMFTFoundations

def Step09_rho (tau xi : ℝ) : ℝ :=
  ((5 : ℝ) / 4) * Real.exp (((1 : ℝ) / 2) * xi ^ 2 - ((25 : ℝ) / 32) * (xi + tau) ^ 2)

theorem v0050_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq tau xi : ℕ → ℝ) (Btau : ℝ)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (hB : 0 ≤ Btau)
    (htau : ∀ q, q < Q → |tau q| ≤ Btau) :
    (∀ (t x : ℝ),
      ((1 : ℝ) / 2) * x ^ 2 - ((25 : ℝ) / 32) * (x + t) ^ 2 =
        -((9 : ℝ) / 32) * (x + ((25 : ℝ) / 9) * t) ^ 2 +
          ((25 : ℝ) / 18) * t ^ 2) ∧
    (∀ (t x : ℝ), 0 < Step09_rho t x) ∧
    (∀ q, q < Q →
      Step09_rho (tau q) (xi q) ≤
        ((5 : ℝ) / 4) * Real.exp (((25 : ℝ) / 18) * Btau ^ 2)) ∧
    sumN Q (fun q => wq q * Step09_rho (tau q) (xi q)) ≤
      ((5 : ℝ) / 4) * Real.exp (((25 : ℝ) / 18) * Btau ^ 2) := by
  have hcomp : ∀ (t x : ℝ),
      ((1 : ℝ) / 2) * x ^ 2 - ((25 : ℝ) / 32) * (x + t) ^ 2 =
        -((9 : ℝ) / 32) * (x + ((25 : ℝ) / 9) * t) ^ 2 +
          ((25 : ℝ) / 18) * t ^ 2 := by
    intro t x
    ring

  have hlog_le : ∀ (t x : ℝ),
      ((1 : ℝ) / 2) * x ^ 2 - ((25 : ℝ) / 32) * (x + t) ^ 2 ≤
        ((25 : ℝ) / 18) * t ^ 2 := by
    intro t x
    rw [hcomp t x]
    have hnonneg : 0 ≤ ((9 : ℝ) / 32) * (x + ((25 : ℝ) / 9) * t) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    nlinarith

  have htau_sq : ∀ q, q < Q → (tau q) ^ 2 ≤ Btau ^ 2 := by
    intro q hq
    have habs := abs_le.mp (htau q hq)
    have hminus : 0 ≤ Btau - tau q := by
      linarith [habs.2]
    have hplus : 0 ≤ Btau + tau q := by
      linarith [habs.1, hB]
    have hprod : 0 ≤ (Btau - tau q) * (Btau + tau q) :=
      mul_nonneg hminus hplus
    have hprod_eq : Btau ^ 2 - (tau q) ^ 2 =
        (Btau - tau q) * (Btau + tau q) := by
      ring
    nlinarith

  have hpoint : ∀ q, q < Q →
      Step09_rho (tau q) (xi q) ≤
        ((5 : ℝ) / 4) * Real.exp (((25 : ℝ) / 18) * Btau ^ 2) := by
    intro q hq
    unfold Step09_rho
    have hbase :
        ((1 : ℝ) / 2) * (xi q) ^ 2 -
            ((25 : ℝ) / 32) * (xi q + tau q) ^ 2 ≤
          ((25 : ℝ) / 18) * Btau ^ 2 := by
      have h1 := hlog_le (tau q) (xi q)
      have h2 := htau_sq q hq
      have hscale : ((25 : ℝ) / 18) * (tau q) ^ 2 ≤
          ((25 : ℝ) / 18) * Btau ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      nlinarith
    have hexp :
        Real.exp (((1 : ℝ) / 2) * (xi q) ^ 2 -
            ((25 : ℝ) / 32) * (xi q + tau q) ^ 2) ≤
          Real.exp (((25 : ℝ) / 18) * Btau ^ 2) :=
      Real.exp_le_exp.mpr hbase
    exact mul_le_mul_of_nonneg_left hexp (by norm_num)

  have hsumN_nonneg : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
    intro n
    induction n with
    | zero =>
        intro f hf
        simp [sumN]
    | succ n ih =>
        intro f hf
        have hsplit : sumN (n + 1) f = sumN n f + f n := by
          simp [sumN, Finset.sum_range_succ]
        rw [hsplit]
        exact add_nonneg
          (ih f (fun i hi => hf i (Nat.lt_succ_of_lt hi)))
          (hf n (Nat.lt_succ_self n))

  have hweighted :
      sumN Q (fun q => wq q * Step09_rho (tau q) (xi q)) ≤
        ((5 : ℝ) / 4) * Real.exp (((25 : ℝ) / 18) * Btau ^ 2) := by
    let M : ℝ := ((5 : ℝ) / 4) * Real.exp (((25 : ℝ) / 18) * Btau ^ 2)
    have hpointM : ∀ q, q < Q → Step09_rho (tau q) (xi q) ≤ M := by
      intro q hq
      simpa [M] using hpoint q hq
    have hdiff_nonneg :
        0 ≤ sumN Q (fun q => wq q * (M - Step09_rho (tau q) (xi q))) := by
      apply hsumN_nonneg
      intro q hq
      exact mul_nonneg (hw_nonneg q hq) (by linarith [hpointM q hq])
    have hdiff_eq :
        sumN Q (fun q => wq q * M) -
            sumN Q (fun q => wq q * Step09_rho (tau q) (xi q)) =
          sumN Q (fun q => wq q * (M - Step09_rho (tau q) (xi q))) := by
      calc
        sumN Q (fun q => wq q * M) -
            sumN Q (fun q => wq q * Step09_rho (tau q) (xi q))
          = sumN Q (fun q => wq q * M -
              wq q * Step09_rho (tau q) (xi q)) :=
              (sumN_minus Q (fun q => wq q * M)
                (fun q => wq q * Step09_rho (tau q) (xi q))).symm
        _ = sumN Q (fun q => wq q * (M - Step09_rho (tau q) (xi q))) := by
              apply sumN_ext
              intro q hq
              ring
    have hsumM : sumN Q (fun q => wq q * M) = M := by
      calc
        sumN Q (fun q => wq q * M) = sumN Q wq * M := by
          exact sumN_scale_r Q M wq
        _ = 1 * M := by rw [hw_sum]
        _ = M := by ring
    have hfinal :
        sumN Q (fun q => wq q * Step09_rho (tau q) (xi q)) ≤ M := by
      linarith [hdiff_nonneg, hdiff_eq, hsumM]
    simpa [M] using hfinal

  refine ⟨hcomp, ?_, hpoint, hweighted⟩
  intro t x
  unfold Step09_rho
  exact mul_pos (by norm_num : (0 : ℝ) < (5 : ℝ) / 4) (Real.exp_pos _)

end V0050Cert
