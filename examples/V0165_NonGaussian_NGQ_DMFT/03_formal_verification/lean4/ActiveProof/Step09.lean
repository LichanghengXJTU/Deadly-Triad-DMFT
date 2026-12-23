import DMFTFoundations

noncomputable section

namespace V0165Cert

open DMFTFoundations

theorem v0165_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ)
    (sig_pi sig_mu C_bound xi tau : ℝ)
    (hsum : sumN Q wq = 1)
    (hrho : ∀ q, q < Q → rho_q q = C_bound)
    (hsigpi : sig_pi ≠ 0)
    (hdiff : (sig_mu ^ 2 - sig_pi ^ 2) ≠ 0) :
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
      = -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2)
    ∧
    (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  have hsigpi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  have hgen :
      xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2)
        = -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)) := by
    field_simp [hsigpi, hsigpi2, hdiff]
    ring
  have hcan :
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2 := by
    ring
  have hw_bound : sumN Q (fun q => wq q * rho_q q) = C_bound := by
    calc
      sumN Q (fun q => wq q * rho_q q)
          = sumN Q (fun q => wq q * C_bound) := by
              apply sumN_ext
              intro q hq
              rw [hrho q hq]
      _ = sumN Q wq * C_bound := by
              exact sumN_scale_r Q C_bound wq
      _ = C_bound := by
              rw [hsum]
              ring
  exact ⟨hgen, hcan, le_of_eq hw_bound⟩

end V0165Cert
