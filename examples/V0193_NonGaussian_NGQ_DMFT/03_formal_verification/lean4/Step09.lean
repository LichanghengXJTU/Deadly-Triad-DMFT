import DMFTFoundations

noncomputable section

namespace V0193Cert

open DMFTFoundations

theorem v0193_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (C_bound : ℝ)
    (sig_pi sig_mu tau xi : ℝ)
    (hmeasure : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound)
    (hsig_pi_ne : sig_pi ≠ 0)
    (hdelta_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2) ∧
      (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
        -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
      (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  have hcanon :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    ring_nf
  have hdelta_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hdelta_pos
  have hgen :
      -((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
        -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    field_simp [hsig_pi_ne, hdelta_ne]
    ring
  have hsum_le_all : ∀ (n : ℕ) (a b : ℕ → ℝ),
      (∀ i, i < n → a i ≤ b i) → sumN n a ≤ sumN n b := by
    intro n
    induction n with
    | zero =>
        intros a b hab
        simp [sumN]
    | succ k ih =>
        intros a b hab
        simp [sumN]
        apply add_le_add
        · apply ih
          intro i hi
          exact hab i (Nat.lt_trans hi (Nat.lt_succ_self k))
        · exact hab k (Nat.lt_succ_self k)
  have hq_ineq : ∀ q, q < Q → wq q * rho_q q ≤ wq q * C_bound := by
    intro q hq
    exact mul_le_mul_of_nonneg_left (hrho_bound q hq) (hw_nonneg q hq)
  have hsum_bound :
      sumN Q (fun q => wq q * rho_q q) ≤ sumN Q (fun q => wq q * C_bound) :=
    hsum_le_all Q (fun q => wq q * rho_q q) (fun q => wq q * C_bound) hq_ineq
  have hsum_scale_eq : sumN Q (fun q => wq q * C_bound) = C_bound := by
    calc
      sumN Q (fun q => wq q * C_bound) = sumN Q (fun q => C_bound * wq q) := by
        apply sumN_ext
        intro i hi
        ring
      _ = C_bound * sumN Q wq := by
        exact sumN_scale_l Q C_bound wq
      _ = C_bound * 1 := by
        rw [hmeasure]
      _ = C_bound := by
        ring
  have hweighted : sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
    calc
      sumN Q (fun q => wq q * rho_q q) ≤ sumN Q (fun q => wq q * C_bound) := hsum_bound
      _ = C_bound := hsum_scale_eq
  exact ⟨hcanon, hgen, hweighted⟩

end V0193Cert
