import DMFTFoundations

noncomputable section

namespace V0037Cert

open DMFTFoundations

theorem v0037_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3)
    (Xhat_eta Xnext_eta Xn_eta Drift_eta xi_eta : ℝ) :
    (((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) * uD
      + ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) * utau
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
          / (Hdd * Htt - Hdt ^ 2))
    ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j, p_pi := fun j => Xnext.p_pi j - Xn.p_pi j, p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift
      - dot3 N M Xhat xi_step
      =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) })
    ∧
    (Xhat_eta * (Xnext_eta - Xn_eta) - Xhat_eta * Drift_eta - Xhat_eta * xi_eta
      = Xhat_eta * (Xnext_eta - (Xn_eta + Drift_eta + xi_eta))) := by
  constructor
  · field_simp [hdet]
    ring
  · constructor
    · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step
    · ring

end V0037Cert
