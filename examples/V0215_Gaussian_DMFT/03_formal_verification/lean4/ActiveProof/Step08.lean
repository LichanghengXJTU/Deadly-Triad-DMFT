import DMFTFoundations

noncomputable section

namespace V0215Cert

open DMFTFoundations

theorem v0215_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * aD + Hdt * atau = uD ∧
     Hdt * aD + Htt * atau = utau ∧
     -(1 / 2) * (uD * aD + utau * atau) =
       -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (dot3 N M Xhat { p_w := fun j => Xnext.p_w j - Xn.p_w j,
                     p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
                     p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
     dot3 N M Xhat { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
                     p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
                     p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }) := by
  dsimp only
  constructor
  · constructor
    · have h17_10 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 1 0 hdet
      dsimp only at h17_10
      simpa using h17_10.2.1
    · constructor
      · have h17_01 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 0 1 hdet
        dsimp only at h17_01
        simpa using h17_01.2.1
      · have h17_10 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 1 0 hdet
        dsimp only at h17_10
        simpa using h17_10.2.2
  · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0215Cert
