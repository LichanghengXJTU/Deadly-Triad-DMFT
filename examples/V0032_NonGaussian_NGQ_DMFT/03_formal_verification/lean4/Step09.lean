import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (C_bound xi tau : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  have hid :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    field_simp
    ring
  have hmono : ∀ (n : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro f g hfg
        simp [sumN]
    | succ n ih =>
        intro f g hfg
        have hrecf : sumN (n + 1) f = sumN n f + f n := by
          simp [sumN]
        have hrecg : sumN (n + 1) g = sumN n g + g n := by
          simp [sumN]
        rw [hrecf, hrecg]
        have hle1 : sumN n f ≤ sumN n g :=
          ih f g (fun i hi => hfg i (Nat.lt_trans hi (Nat.lt_succ_self n)))
        have hle2 : f n ≤ g n := hfg n (Nat.lt_succ_self n)
        linarith
  have hterm : ∀ q, q < Q → wq q * rho_q q ≤ wq q * C_bound := by
    intro q hq
    exact mul_le_mul_of_nonneg_left (hrho_le q hq) (hw_nonneg q hq)
  have hsum_le :
      sumN Q (fun q => wq q * rho_q q) ≤
        sumN Q (fun q => wq q * C_bound) := by
    exact hmono Q (fun q => wq q * rho_q q)
      (fun q => wq q * C_bound) hterm
  have hscale : sumN Q (fun q => wq q * C_bound) = C_bound := by
    rw [sumN_scale_r Q C_bound wq, hsum]
    ring
  refine ⟨hid, ?_⟩
  rwa [hscale] at hsum_le

end V0032Cert

end
