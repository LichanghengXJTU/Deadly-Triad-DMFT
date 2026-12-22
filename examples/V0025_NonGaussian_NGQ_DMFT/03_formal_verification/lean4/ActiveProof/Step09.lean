import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (sig_pi sig_mu xi tau C_bound : ℝ)
    (wq rho_q : ℕ → ℝ)
    (h_sigpi : sig_pi ≠ 0)
    (h_delta : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    (h_weight : sumN Q wq = 1)
    (h_residual_nonneg :
      0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q)) :
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) =
      -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 h_sigpi
    field_simp [h_sigpi, hsig2, h_delta]
    ring
  constructor
  · field_simp
    ring
  · have hsub : sumN Q (fun q => wq q * C_bound - wq q * rho_q q)
        = sumN Q (fun q => wq q * C_bound) -
          sumN Q (fun q => wq q * rho_q q) := by
      exact sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
    have hscale : sumN Q (fun q => wq q * C_bound) = sumN Q wq * C_bound := by
      exact sumN_scale_r Q C_bound wq
    rw [hsub, hscale, h_weight] at h_residual_nonneg
    linarith

end V0025Cert

end
