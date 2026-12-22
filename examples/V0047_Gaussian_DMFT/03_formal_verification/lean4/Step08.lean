import DMFTFoundations

noncomputable section

namespace V0047Cert

open DMFTFoundations

theorem v0047_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3) :
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
          ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
        Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        yD * uD + ytau * utau) ∧
    (-(1 / 2) *
        (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (dot3 N M Xhat
          { p_w := fun j => Xnext.p_w j - Xn.p_w j,
            p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
            p_mu := fun j => Xnext.p_mu j - Xn.p_mu j } -
        dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }) := by
  have h17 :=
    eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau yD ytau hdet
  have h19 :=
    eq19_post_hst_linear_response_phase_grouping
      N M Xn Xnext Xhat Drift xi_step
  dsimp only at h17
  constructor
  · exact h17.2.1
  · constructor
    · exact h17.2.2
    · exact h19

end V0047Cert
