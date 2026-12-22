import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rhoq : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (hrho_bound : ∀ q, q < Q → rhoq q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rhoq q) ≤ C_bound := by
  have hcomp :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    ring
  have hmono :
      ∀ (n : ℕ) (f g : ℕ → ℝ),
        (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro f g hfg
        simp [sumN]
    | succ n ih =>
        intro f g hfg
        have hprev : sumN n f ≤ sumN n g :=
          ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
        have hlast : f n ≤ g n :=
          hfg n (Nat.lt_succ_self n)
        simp [sumN]
        linarith
  have hpoint :
      ∀ q, q < Q → wq q * rhoq q ≤ wq q * C_bound := by
    intro q hq
    exact mul_le_mul_of_nonneg_left (hrho_bound q hq) (hw_nonneg q hq)
  have hsum_le :
      sumN Q (fun q => wq q * rhoq q)
        ≤ sumN Q (fun q => wq q * C_bound) :=
    hmono Q (fun q => wq q * rhoq q) (fun q => wq q * C_bound) hpoint
  have hsum_const : sumN Q (fun q => wq q * C_bound) = C_bound := by
    rw [sumN_scale_r Q C_bound wq, hw_sum]
    ring
  exact ⟨hcomp, le_trans hsum_le (le_of_eq hsum_const)⟩

end V0040Cert
