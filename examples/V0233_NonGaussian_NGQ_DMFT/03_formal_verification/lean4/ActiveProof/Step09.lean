import DMFTFoundations

noncomputable section

namespace V0233Cert

open DMFTFoundations

theorem v0233_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq xiq : ℕ → ℝ)
    (sig_pi sig_mu tau xi C_bound : ℝ)
    (h_w_sum : sumN Q wq = 1)
    (h_margin :
      0 ≤ sumN Q
        (fun q => wq q *
          (C_bound - rho_compact_R sig_pi sig_mu tau (xiq q)))) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
        -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
      ∧ (sumN Q
          (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q))
          ≤ C_bound) := by
  constructor
  · ring
  · have hsplit :
        sumN Q
            (fun q => wq q *
              (C_bound - rho_compact_R sig_pi sig_mu tau (xiq q)))
          = C_bound -
            sumN Q
              (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) := by
      calc
        sumN Q
            (fun q => wq q *
              (C_bound - rho_compact_R sig_pi sig_mu tau (xiq q)))
            = sumN Q
                (fun q =>
                  wq q * C_bound -
                    wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) := by
              apply sumN_ext
              intro q hq
              ring
        _ = sumN Q (fun q => wq q * C_bound) -
              sumN Q
                (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) := by
              exact sumN_minus Q
                (fun q => wq q * C_bound)
                (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q))
        _ = C_bound -
              sumN Q
                (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) := by
              have hscale :
                  sumN Q (fun q => wq q * C_bound) =
                    sumN Q wq * C_bound := by
                exact sumN_scale_r Q C_bound wq
              rw [hscale, h_w_sum]
              ring
    have hdiff :
        0 ≤ C_bound -
          sumN Q
            (fun q => wq q * rho_compact_R sig_pi sig_mu tau (xiq q)) := by
      rw [← hsplit]
      exact h_margin
    linarith

end V0233Cert
