import DMFTFoundations

noncomputable section

namespace V0061Cert

open DMFTFoundations

theorem v0061_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ)
    (C_bound sig_pi sig_mu tau xi B_tau : ℝ)
    (h_sig_pi_pos : 0 < sig_pi)
    (h_sig_gap : sig_pi < sig_mu)
    (h_weight_sum : sumN Q wq = 1)
    (h_compact_bound : C_bound = rho_compact_R (4 / 5 : ℝ) (1 : ℝ) tau xi)
    (h_weighted_deficit_nonneg :
      0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q))) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2)
    ∧ (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  constructor
  · field_simp
    ring
  · have h_deficit_split :
        sumN Q (fun q => wq q * (C_bound - rho_q q))
          = sumN Q (fun q => wq q * C_bound)
            - sumN Q (fun q => wq q * rho_q q) := by
      calc
        sumN Q (fun q => wq q * (C_bound - rho_q q))
            = sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
              refine sumN_ext Q
                (fun q => wq q * (C_bound - rho_q q))
                (fun q => wq q * C_bound - wq q * rho_q q) ?_
              intro q hq
              ring
        _ = sumN Q (fun q => wq q * C_bound)
              - sumN Q (fun q => wq q * rho_q q) := by
              exact sumN_minus Q
                (fun q => wq q * C_bound)
                (fun q => wq q * rho_q q)
    have h_bound_sum : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, h_weight_sum]
      ring
    have h_ineq : 0 ≤ C_bound - sumN Q (fun q => wq q * rho_q q) := by
      rw [← h_bound_sum, ← h_deficit_split]
      exact h_weighted_deficit_nonneg
    linarith

end V0061Cert
