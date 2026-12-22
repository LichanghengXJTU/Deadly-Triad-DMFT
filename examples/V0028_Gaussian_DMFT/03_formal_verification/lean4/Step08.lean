import DMFTFoundations
noncomputable section
namespace V0028Cert
open DMFTFoundations

theorem v0028_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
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
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }) := by
  constructor
  · have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
        Hdd Hdt Htt uD utau 0 0 hdet
    dsimp only at h17
    have hhalf := h17.2.2
    have h2 := congrArg (fun t : ℝ => (-2 : ℝ) * t) hhalf
    have h3 :
        uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (1 / (Hdd * Htt - Hdt ^ 2)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
      calc
        uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
            utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
            = (-2 : ℝ) * (-(1 / 2) *
                (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
                  utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
              ring
        _ = (-2 : ℝ) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
                (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := h2
        _ = (1 / (Hdd * Htt - Hdt ^ 2)) *
                (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
              field_simp [hdet]
              ring
    calc
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          = (1 / (Hdd * Htt - Hdt ^ 2)) *
              (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := h3
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
              (Hdd * Htt - Hdt ^ 2) := by ring
  · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0028Cert
