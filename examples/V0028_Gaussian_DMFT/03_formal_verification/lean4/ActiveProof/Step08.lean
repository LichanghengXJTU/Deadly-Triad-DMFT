import DMFTFoundations

noncomputable section

namespace V0028Cert

open DMFTFoundations

theorem v0028_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (X_n X_next X_hat Drift xi_step : Param3)
    (Hdd Hdt Htt uD u_tau : ℝ) (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
    (let detH := Hdd * Htt - Hdt ^ 2;
     let aD := (Htt * uD - Hdt * u_tau) / detH;
     let a_tau := (-Hdt * uD + Hdd * u_tau) / detH;
     uD * aD + u_tau * a_tau =
       (Htt * uD ^ 2 - 2 * Hdt * uD * u_tau + Hdd * u_tau ^ 2) / detH)
    ∧
    (dot3 N M X_hat
       { p_w := fun j => X_next.p_w j - X_n.p_w j,
         p_pi := fun j => X_next.p_pi j - X_n.p_pi j,
         p_mu := fun j => X_next.p_mu j - X_n.p_mu j }
     - dot3 N M X_hat Drift - dot3 N M X_hat xi_step =
     dot3 N M X_hat
       { p_w := fun j => X_next.p_w j - (X_n.p_w j + Drift.p_w j + xi_step.p_w j),
         p_pi := fun j => X_next.p_pi j - (X_n.p_pi j + Drift.p_pi j + xi_step.p_pi j),
         p_mu := fun j => X_next.p_mu j - (X_n.p_mu j + Drift.p_mu j + xi_step.p_mu j) }) := by
  constructor
  · dsimp only
    field_simp [hdet]
    ring
  · exact eq19_post_hst_linear_response_phase_grouping N M X_n X_next X_hat Drift xi_step

end V0028Cert

end
