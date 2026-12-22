import DMFTFoundations

noncomputable section

namespace V0059Cert

open DMFTFoundations

def Step09_rho (xi tau : ℝ) : ℝ :=
  Real.exp (Real.log (5 / 4 : ℝ) - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
    (25 / 18 : ℝ) * tau ^ 2)

def Step09_C_bound (Btau : ℝ) : ℝ :=
  (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2)

theorem v0059_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (Btau : ℝ) (wq xi tau : ℕ → ℝ)
    (hB : 0 ≤ Btau)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (htau : ∀ q, q < Q → |tau q| ≤ Btau) :
    (∀ q, q < Q →
      (1 / 2 : ℝ) * (xi q) ^ 2 -
          (25 / 32 : ℝ) * (xi q + tau q) ^ 2 =
        -(9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2 +
          (25 / 18 : ℝ) * (tau q) ^ 2) ∧
    sumN Q (fun q => wq q * Step09_rho (xi q) (tau q)) ≤
      Step09_C_bound Btau := by
  have hcs : ∀ q, q < Q →
      (1 / 2 : ℝ) * (xi q) ^ 2 -
          (25 / 32 : ℝ) * (xi q + tau q) ^ 2 =
        -(9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2 +
          (25 / 18 : ℝ) * (tau q) ^ 2 := by
    intro q hq
    ring
  constructor
  · exact hcs
  · have hB_nonneg : 0 ≤ Btau := hB
    have hrho_bound : ∀ ξ τ B : ℝ, |τ| ≤ B → Step09_rho ξ τ ≤ Step09_C_bound B := by
      intro ξ τ B hτB
      unfold Step09_rho Step09_C_bound
      have h5pos : (0 : ℝ) < 5 / 4 := by norm_num
      have hquad_neg : -(9 / 32 : ℝ) * (ξ + (25 / 9 : ℝ) * τ) ^ 2 ≤ 0 := by
        have hsq : 0 ≤ (ξ + (25 / 9 : ℝ) * τ) ^ 2 := sq_nonneg _
        have hcoef : (0 : ℝ) ≤ 9 / 32 := by norm_num
        have hmul_nonneg : 0 ≤ (9 / 32 : ℝ) * (ξ + (25 / 9 : ℝ) * τ) ^ 2 := by
          exact mul_nonneg hcoef hsq
        nlinarith
      have hbounds := abs_le.mp hτB
      rcases hbounds with ⟨hneg, hpos⟩
      have htau_sq_le : τ ^ 2 ≤ B ^ 2 := by
        have hdiff : 0 ≤ B - τ := by linarith [hpos]
        have hsum : 0 ≤ B + τ := by linarith [hneg]
        have hprod : 0 ≤ (B - τ) * (B + τ) := mul_nonneg hdiff hsum
        nlinarith
      have hcoef_nonneg : (0 : ℝ) ≤ 25 / 18 := by norm_num
      have hmul2 : (25 / 18 : ℝ) * τ ^ 2 ≤ (25 / 18 : ℝ) * B ^ 2 :=
        mul_le_mul_of_nonneg_left htau_sq_le hcoef_nonneg
      have hexp_le :
          Real.log (5 / 4 : ℝ) -
              (9 / 32 : ℝ) * (ξ + (25 / 9 : ℝ) * τ) ^ 2 +
                (25 / 18 : ℝ) * τ ^ 2
            ≤ Real.log (5 / 4 : ℝ) + (25 / 18 : ℝ) * B ^ 2 := by
        linarith
      calc
        Real.exp (Real.log (5 / 4 : ℝ) -
            (9 / 32 : ℝ) * (ξ + (25 / 9 : ℝ) * τ) ^ 2 +
              (25 / 18 : ℝ) * τ ^ 2)
            ≤ Real.exp (Real.log (5 / 4 : ℝ) + (25 / 18 : ℝ) * B ^ 2) := by
              exact Real.exp_le_exp.mpr hexp_le
        _ = (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B ^ 2) := by
              rw [Real.exp_add, Real.exp_log h5pos]
    have sumN_nonneg_local : ∀ (n : ℕ) (f : ℕ → ℝ),
        (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
      intro n f hf
      induction n with
      | zero =>
          have hzero_ext : sumN 0 f = sumN 0 (fun _ => 0) :=
            sumN_ext 0 f (fun _ => 0) (by
              intro i hi
              exact False.elim (Nat.not_lt_zero i hi))
          have hzero : sumN 0 f = 0 := by
            calc
              sumN 0 f = sumN 0 (fun _ => 0) := hzero_ext
              _ = 0 := sumN_zero 0
          exact hzero.symm ▸ le_rfl
      | succ m ih =>
          have hprev : 0 ≤ sumN m f :=
            ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
          have hn : 0 ≤ f m := hf m (Nat.lt_succ_self m)
          have hsplit : sumN (m + 1) f = sumN m f + f m := by
            simp [sumN, add_comm]
          rw [hsplit]
          exact add_nonneg hprev hn
    have hwρ_le : ∀ q, q < Q →
        wq q * Step09_rho (xi q) (tau q) ≤ wq q * Step09_C_bound Btau := by
      intro q hq
      exact mul_le_mul_of_nonneg_left
        (hrho_bound (xi q) (tau q) Btau (htau q hq))
        (hw_nonneg q hq)
    have hdiff_nonneg : ∀ q, q < Q →
        0 ≤ wq q * Step09_C_bound Btau -
          wq q * Step09_rho (xi q) (tau q) := by
      intro q hq
      exact sub_nonneg.mpr (hwρ_le q hq)
    have hsum_diff_nonneg :
        0 ≤ sumN Q (fun q => wq q * Step09_C_bound Btau -
          wq q * Step09_rho (xi q) (tau q)) :=
      sumN_nonneg_local Q
        (fun q => wq q * Step09_C_bound Btau -
          wq q * Step09_rho (xi q) (tau q))
        hdiff_nonneg
    have hsum_diff_eq :
        sumN Q (fun q => wq q * Step09_C_bound Btau -
          wq q * Step09_rho (xi q) (tau q)) =
          sumN Q (fun q => wq q * Step09_C_bound Btau) -
            sumN Q (fun q => wq q * Step09_rho (xi q) (tau q)) := by
      exact sumN_minus Q (fun q => wq q * Step09_C_bound Btau)
        (fun q => wq q * Step09_rho (xi q) (tau q))
    have hsum_const :
        sumN Q (fun q => wq q * Step09_C_bound Btau) =
          Step09_C_bound Btau := by
      calc
        sumN Q (fun q => wq q * Step09_C_bound Btau) =
          Step09_C_bound Btau * sumN Q wq := by
            rw [sumN_scale_r Q (Step09_C_bound Btau) wq]
            ring
        _ = Step09_C_bound Btau := by
            rw [hw_sum]
            ring
    have htarget_nonneg :
        0 ≤ Step09_C_bound Btau -
          sumN Q (fun q => wq q * Step09_rho (xi q) (tau q)) := by
      rw [← hsum_const, ← hsum_diff_eq]
      exact hsum_diff_nonneg
    linarith [htarget_nonneg, hB_nonneg]

end V0059Cert
