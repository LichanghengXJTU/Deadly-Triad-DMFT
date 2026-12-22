import DMFTFoundations

noncomputable section
namespace V0045Cert
open DMFTFoundations

theorem v0045_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rhoQ : ℕ → ℝ) (C_bound xi tau : ℝ)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (hrho : ∀ q, q < Q → rhoQ q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -((9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2)
        + (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rhoQ q) ≤ C_bound := by
  have h_id :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -((9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2)
          + (25 / 18 : ℝ) * tau ^ 2 := by
    ring_nf
  constructor
  · exact h_id
  · have hmono : ∀ (n : ℕ) (f g : ℕ → ℝ),
        (∀ q, q < n → f q ≤ g q) → sumN n f ≤ sumN n g := by
      intro n
      induction n with
      | zero =>
          intro f g h
          simp [sumN]
      | succ n ih =>
          intro f g h
          change sumN n f + f n ≤ sumN n g + g n
          have hn : f n ≤ g n := h n (Nat.lt_succ_self n)
          have hlt : ∀ q, q < n → f q ≤ g q := by
            intro q hq
            exact h q (Nat.lt_trans hq (Nat.lt_succ_self n))
          have hsum : sumN n f ≤ sumN n g := ih f g hlt
          exact add_le_add hsum hn
    have hpoint : ∀ q, q < Q → wq q * rhoQ q ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho q hq) (hw_nonneg q hq)
    have hsum_le :
        sumN Q (fun q => wq q * rhoQ q) ≤
          sumN Q (fun q => wq q * C_bound) :=
      hmono Q (fun q => wq q * rhoQ q) (fun q => wq q * C_bound) hpoint
    have hscale : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hw_sum]
      ring
    calc
      sumN Q (fun q => wq q * rhoQ q)
          ≤ sumN Q (fun q => wq q * C_bound) := hsum_le
      _ = C_bound := hscale

end V0045Cert
