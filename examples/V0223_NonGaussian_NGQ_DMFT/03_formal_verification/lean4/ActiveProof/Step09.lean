import DMFTFoundations

noncomputable section

namespace V0223Cert

open DMFTFoundations

theorem Step09_sumN_nonneg (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  induction n with
  | zero =>
      simp [sumN]
  | succ n ih =>
      simp only [sumN]
      have ih' : 0 ≤ sumN n f :=
        ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hn : 0 ≤ f n := hf n (Nat.lt_succ_self n)
      linarith

theorem v0223_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ)
    (sig_pi sig_mu tau xi C_bound : ℝ)
    (hsig_pi : 0 < sig_pi)
    (hsig_mu : sig_pi < sig_mu)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q → rho_q q ≤ C_bound) :
    (xi ^ 2 / 2 - ((25 : ℝ) / 32) * (xi + tau) ^ 2 =
      -(((9 : ℝ) / 32) * (xi + ((25 : ℝ) / 9) * tau) ^ 2)
        + ((25 : ℝ) / 18) * tau ^ 2)
    ∧
    (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
      -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧
    (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  have hcanon :
      xi ^ 2 / 2 - ((25 : ℝ) / 32) * (xi + tau) ^ 2 =
        -(((9 : ℝ) / 32) * (xi + ((25 : ℝ) / 9) * tau) ^ 2)
          + ((25 : ℝ) / 18) * tau ^ 2 := by
    ring
  have hdiff : 0 < sig_mu - sig_pi := by linarith
  have hsumpos : 0 < sig_mu + sig_pi := by linarith
  have hDelta : 0 < sig_mu ^ 2 - sig_pi ^ 2 := by
    have hprod : 0 < (sig_mu - sig_pi) * (sig_mu + sig_pi) :=
      mul_pos hdiff hsumpos
    nlinarith [hprod]
  have hsigpi_ne : sig_pi ≠ 0 := ne_of_gt hsig_pi
  have hDelta_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hDelta
  have hgen :
      -((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2 =
        -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    field_simp [hsigpi_ne, hDelta_ne]
    ring
  have hweighted : sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
    have hnonneg : 0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q)) := by
      apply Step09_sumN_nonneg
      intro q hq
      exact mul_nonneg (hw_nonneg q hq) (sub_nonneg.mpr (hrho q hq))
    have hsplit :
        sumN Q (fun q => wq q * (C_bound - rho_q q)) =
          sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      apply sumN_ext
      intro q hq
      ring
    have hdiff_eq :
        sumN Q (fun q => wq q * (C_bound - rho_q q)) =
          C_bound - sumN Q (fun q => wq q * rho_q q) := by
      rw [hsplit]
      rw [sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)]
      rw [sumN_scale_r Q C_bound wq, hsum]
      ring
    linarith
  exact ⟨hcanon, hgen, hweighted⟩

end V0223Cert
