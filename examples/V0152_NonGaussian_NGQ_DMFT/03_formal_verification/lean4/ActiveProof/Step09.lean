import DMFTFoundations

noncomputable section

namespace V0152Cert

open DMFTFoundations

theorem v0152_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (sig_pi sig_mu xi tau : ℝ)
    (tau_p xi_p wq : ℕ → ℝ) (C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hwq : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q →
      rho_compact_R sig_pi sig_mu (tau_p q) (xi_p q) ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        (-(9 / 32 : ℝ)) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu (tau_p q) (xi_p q))
        ≤ C_bound := by
  constructor
  · have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have h9 : (9 : ℝ) ≠ 0 := by norm_num
    have h18 : (18 : ℝ) ≠ 0 := by norm_num
    have h32 : (32 : ℝ) ≠ 0 := by norm_num
    field_simp [h2, h9, h18, h32]
    ring
  · have hmono :
        ∀ (n : ℕ) (f g : ℕ → ℝ),
          (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
      intro n
      induction n with
      | zero =>
          intro f g hfg
          simp [sumN]
      | succ n ih =>
          intro f g hfg
          have h1 : sumN n f ≤ sumN n g :=
            ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
          have h2' : f n ≤ g n :=
            hfg n (Nat.lt_succ_self n)
          have hf : sumN (n + 1) f = sumN n f + f n := by
            simp [sumN, add_comm]
          have hg : sumN (n + 1) g = sumN n g + g n := by
            simp [sumN, add_comm]
          rw [hf, hg]
          exact add_le_add h1 h2'
    have hpoint : ∀ q, q < Q →
        wq q * rho_compact_R sig_pi sig_mu (tau_p q) (xi_p q) ≤
          wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho q hq) (hwq q hq)
    have hweighted :
        sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu (tau_p q) (xi_p q))
          ≤ sumN Q (fun q => wq q * C_bound) :=
      hmono Q _ _ hpoint
    have hconst : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hsum]
      ring
    calc
      sumN Q (fun q => wq q * rho_compact_R sig_pi sig_mu (tau_p q) (xi_p q))
          ≤ sumN Q (fun q => wq q * C_bound) := hweighted
      _ = C_bound := hconst

end V0152Cert

end
