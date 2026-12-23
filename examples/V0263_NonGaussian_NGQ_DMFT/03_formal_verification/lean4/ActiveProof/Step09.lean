import DMFTFoundations

noncomputable section

namespace V0263Cert

open DMFTFoundations

theorem v0263_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (tau xi sig_pi sig_mu B_tau C_bound : ℝ)
    (wq rho_q : ℕ → ℝ)
    (hsig_pi : 0 < sig_pi)
    (hgap : sig_pi < sig_mu)
    (hBtau : 0 ≤ B_tau)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_nonneg : ∀ q, q < Q → 0 ≤ rho_q q)
    (hrho_ub : ∀ q, q < Q → rho_q q ≤ C_bound)
    (hsurplus : 0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q))) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  have hcan :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    ring
  have hweighted_eq :
      sumN Q (fun q => wq q * (C_bound - rho_q q))
        = C_bound - sumN Q (fun q => wq q * rho_q q) := by
    have hstep1 :
        sumN Q (fun q => wq q * (C_bound - rho_q q))
          = sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
      apply sumN_ext Q
      intro q hq
      ring
    rw [hstep1, sumN_minus]
    rw [sumN_scale_r Q C_bound wq]
    rw [hw_sum]
    ring
  have hweighted_le : sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
    rw [hweighted_eq] at hsurplus
    linarith
  exact ⟨hcan, hweighted_le⟩

end V0263Cert

end
