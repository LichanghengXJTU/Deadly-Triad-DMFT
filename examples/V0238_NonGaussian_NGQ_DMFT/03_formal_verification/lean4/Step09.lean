import DMFTFoundations

noncomputable section

namespace V0238Cert

open DMFTFoundations

lemma Step09_sumN_mono_le (n : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n generalizing f g with
  | zero =>
      have hf0 : sumN 0 f = 0 := by
        calc
          sumN 0 f = sumN 0 (fun _ => (0 : ℝ)) := by
            apply sumN_ext
            intro i hi
            exact False.elim (Nat.not_lt_zero i hi)
          _ = 0 := sumN_zero 0
      have hg0 : sumN 0 g = 0 := by
        calc
          sumN 0 g = sumN 0 (fun _ => (0 : ℝ)) := by
            apply sumN_ext
            intro i hi
            exact False.elim (Nat.not_lt_zero i hi)
          _ = 0 := sumN_zero 0
      simpa [hf0, hg0] using (le_refl 0 : (0 : ℝ) ≤ 0)
  | succ n ih =>
      have hprev : sumN n f ≤ sumN n g :=
        ih f g (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have hlast : f n ≤ g n := h n (Nat.lt_succ_self n)
      simpa [sumN] using add_le_add hprev hlast

theorem v0238_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (xi tau C_bound : ℝ) (wq rho_q : ℕ → ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring_nf
  · have hpoint :
        ∀ q, q < Q → wq q * rho_q q ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho_le q hq) (hw_nonneg q hq)
    have hsum_le :
        sumN Q (fun q => wq q * rho_q q) ≤ sumN Q (fun q => wq q * C_bound) :=
      Step09_sumN_mono_le Q (fun q => wq q * rho_q q)
        (fun q => wq q * C_bound) hpoint
    calc
      sumN Q (fun q => wq q * rho_q q) ≤ sumN Q (fun q => wq q * C_bound) := hsum_le
      _ = C_bound := by
        rw [sumN_scale_r Q C_bound wq]
        rw [hw_sum]
        exact one_mul C_bound

end V0238Cert
