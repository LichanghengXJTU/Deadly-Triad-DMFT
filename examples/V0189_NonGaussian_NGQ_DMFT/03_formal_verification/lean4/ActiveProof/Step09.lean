import DMFTFoundations

noncomputable section

namespace V0189Cert

open DMFTFoundations

theorem v0189_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (tau xi C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hterm : ∀ q, q < Q → wq q * rho_q q ≤ C_bound * wq q) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
      ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hsum_le : ∀ (n : ℕ) (f g : ℕ → ℝ),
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
          have hlast : f n ≤ g n := hfg n (Nat.lt_succ_self n)
          calc
            sumN (n + 1) f = sumN n f + f n := by
              simp [sumN, Finset.sum_range_succ]
            _ ≤ sumN n g + g n := add_le_add hprev hlast
            _ = sumN (n + 1) g := by
              simp [sumN, Finset.sum_range_succ]
    have hbound_le :
        sumN Q (fun q => wq q * rho_q q)
          ≤ sumN Q (fun q => C_bound * wq q) :=
      hsum_le Q (fun q => wq q * rho_q q) (fun q => C_bound * wq q)
        (fun q hq => hterm q hq)
    have hscale :
        sumN Q (fun q => C_bound * wq q) = C_bound * sumN Q wq :=
      sumN_scale_l Q C_bound wq
    calc
      sumN Q (fun q => wq q * rho_q q)
          ≤ sumN Q (fun q => C_bound * wq q) := hbound_le
      _ = C_bound * sumN Q wq := hscale
      _ = C_bound := by
        rw [hsum, mul_one]

end V0189Cert
