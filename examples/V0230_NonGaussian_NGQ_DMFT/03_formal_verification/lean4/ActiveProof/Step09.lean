import DMFTFoundations

noncomputable section

namespace V0230Cert

open DMFTFoundations

theorem Step09_sumN_nonneg (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  revert hf
  induction n with
  | zero =>
      intro hf
      dsimp only [sumN]
      exact le_refl (0 : ℝ)
  | succ n ih =>
      intro hf
      have hfn_sub : ∀ i, i < n → 0 ≤ f i := by
        intro i hi
        exact hf i (Nat.lt_trans hi (Nat.lt_succ_self n))
      have ih' : 0 ≤ sumN n f := ih hfn_sub
      have hfn : 0 ≤ f n := hf n (Nat.lt_succ_self n)
      dsimp only [sumN]
      linarith

theorem Step09_sumN_le_of_pointwise (n : ℕ) (f g : ℕ → ℝ)
    (hfg : ∀ i, i < n → f i ≤ g i) : sumN n f ≤ sumN n g := by
  have hdiff_nonneg : 0 ≤ sumN n (fun i => g i - f i) := by
    apply Step09_sumN_nonneg
    intro i hi
    have h := hfg i hi
    linarith
  have hsub : sumN n (fun i => g i - f i) = sumN n g - sumN n f := by
    exact sumN_minus n g f
  linarith

theorem v0230_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq : ℕ → ℝ) (tauq : ℕ → ℝ) (tau xi C_bound : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q →
      rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tauq q) xi ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tauq q) xi)
      ≤ C_bound := by
  constructor
  · ring
  · have hpoint : ∀ q, q < Q →
        wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tauq q) xi
          ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho q hq) (hw_nonneg q hq)
    have hsum_le :
        sumN Q (fun q => wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tauq q) xi)
          ≤ sumN Q (fun q => wq q * C_bound) :=
      Step09_sumN_le_of_pointwise Q
        (fun q => wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tauq q) xi)
        (fun q => wq q * C_bound) hpoint
    calc
      sumN Q (fun q => wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tauq q) xi)
          ≤ sumN Q (fun q => wq q * C_bound) := hsum_le
      _ = sumN Q wq * C_bound := by
          exact sumN_scale_r Q C_bound wq
      _ = 1 * C_bound := by rw [hw_sum]
      _ = C_bound := by ring

end V0230Cert
