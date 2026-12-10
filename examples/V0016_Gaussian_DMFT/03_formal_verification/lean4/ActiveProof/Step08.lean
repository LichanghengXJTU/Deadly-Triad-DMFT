import DMFTFoundations

noncomputable section

namespace V0016Cert

open DMFTFoundations

theorem v0016_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3)
    (eta_n eta_next eta_hat eta_drift eta_noise : ℝ) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j } -
      dot3 N M Xhat Drift - dot3 N M Xhat xi_step +
      (eta_hat * (eta_next - eta_n) - eta_hat * eta_drift -
        eta_hat * eta_noise) =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) } +
      eta_hat * (eta_next - (eta_n + eta_drift + eta_noise))) := by
  constructor
  · field_simp [hdet]
    ring
  · have h3 := eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step
    rw [h3]
    ring

end V0016Cert

end
