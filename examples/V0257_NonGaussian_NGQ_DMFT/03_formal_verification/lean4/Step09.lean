import DMFTFoundations

noncomputable section

namespace V0257Cert

open DMFTFoundations

theorem v0257_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (tau xi C_bound : ℝ) (wq rhoq : ℕ → ℝ)
    (hsum : sumN Q wq = 1)
    (hw : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q → rhoq q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2) ∧
      sumN Q (fun q => wq q * rhoq q) ≤ C_bound := by
  have hsquare :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    field_simp
    ring
  have hnonneg_sum :
      ∀ (n : ℕ) (f : ℕ → ℝ),
        (∀ q, q < n → 0 ≤ f q) → 0 ≤ sumN n f := by
    intro n
    induction n with
    | zero =>
        intro f hf
        simp [sumN]
    | succ n ih =>
        intro f hf
        have hprev : 0 ≤ sumN n f :=
          ih f (fun q hq => hf q (Nat.lt_succ_of_lt hq))
        have hlast : 0 ≤ f n := hf n (Nat.lt_succ_self n)
        have hcomb : 0 ≤ sumN n f + f n := add_nonneg hprev hlast
        simpa [sumN, add_comm] using hcomb
  have hterm_nonneg :
      ∀ q, q < Q → 0 ≤ C_bound * wq q - wq q * rhoq q := by
    intro q hq
    have h1 : rhoq q ≤ C_bound := hrho q hq
    have h2 : 0 ≤ wq q := hw q hq
    have hmul : wq q * rhoq q ≤ wq q * C_bound :=
      mul_le_mul_of_nonneg_left h1 h2
    have hcomm : wq q * C_bound = C_bound * wq q := by ring
    linarith
  have hdiff_nonneg :
      0 ≤ sumN Q (fun q => C_bound * wq q - wq q * rhoq q) :=
    hnonneg_sum Q (fun q => C_bound * wq q - wq q * rhoq q)
      hterm_nonneg
  have hsplit :
      sumN Q (fun q => C_bound * wq q - wq q * rhoq q)
        = sumN Q (fun q => C_bound * wq q)
          - sumN Q (fun q => wq q * rhoq q) :=
    sumN_minus Q (fun q => C_bound * wq q)
      (fun q => wq q * rhoq q)
  have hscale :
      sumN Q (fun q => C_bound * wq q) = C_bound := by
    rw [sumN_scale_l Q C_bound wq, hsum, mul_one]
  have htmp :
      0 ≤ sumN Q (fun q => C_bound * wq q)
        - sumN Q (fun q => wq q * rhoq q) := by
    rw [← hsplit]
    exact hdiff_nonneg
  have hineq :
      0 ≤ C_bound - sumN Q (fun q => wq q * rhoq q) := by
    rw [hscale] at htmp
    exact htmp
  have hbound : sumN Q (fun q => wq q * rhoq q) ≤ C_bound := by
    linarith
  exact ⟨hsquare, hbound⟩

end V0257Cert
