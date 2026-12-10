import DMFTFoundations

noncomputable section

namespace V0029Cert

open DMFTFoundations

theorem v0029_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3) :
    (Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = uD) ∧
    ((Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Htt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = utau) ∧
    ((uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }))) := by
  constructor
  · field_simp [hdet]
    ring
  · constructor
    · field_simp [hdet]
      ring
    · constructor
      · field_simp [hdet]
        ring
      · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0029Cert
