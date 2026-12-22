import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq tau_q xi_q : ℕ → ℝ)
    (tau xi C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hweighted_slack :
      0 ≤ sumN Q (fun q =>
        wq q * (C_bound - rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q))))
    : ((1 : ℝ) / 2 * xi ^ 2 - (25 : ℝ) / 32 * (xi + tau) ^ 2 =
        -((9 : ℝ) / 32) * (xi + (25 : ℝ) / 9 * tau) ^ 2 +
          (25 : ℝ) / 18 * tau ^ 2)
      ∧
      (sumN Q (fun q =>
        wq q * rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q)) ≤ C_bound) := by
  have hscalar :
      (1 : ℝ) / 2 * xi ^ 2 - (25 : ℝ) / 32 * (xi + tau) ^ 2 =
        -((9 : ℝ) / 32) * (xi + (25 : ℝ) / 9 * tau) ^ 2 +
          (25 : ℝ) / 18 * tau ^ 2 := by
    field_simp
    ring
  have hrewrite :
      sumN Q (fun q =>
        wq q * (C_bound - rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q)))
        =
      sumN Q (fun q =>
        C_bound * wq q -
          wq q * rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q)) := by
    apply sumN_ext Q
    intro q _
    ring
  have hsplit :
      sumN Q (fun q =>
        C_bound * wq q -
          wq q * rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q))
        =
      C_bound -
        sumN Q (fun q =>
          wq q * rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q)) := by
    rw [sumN_minus Q (fun q => C_bound * wq q)
          (fun q => wq q * rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q))]
    rw [sumN_scale_l Q C_bound wq]
    rw [hsum]
    ring
  have hbound :
      sumN Q (fun q =>
        wq q * rho_compact_R ((4 : ℝ) / 5) 1 (tau_q q) (xi_q q)) ≤ C_bound := by
    rw [hrewrite, hsplit] at hweighted_slack
    linarith
  exact ⟨hscalar, hbound⟩

end V0033Cert

end
