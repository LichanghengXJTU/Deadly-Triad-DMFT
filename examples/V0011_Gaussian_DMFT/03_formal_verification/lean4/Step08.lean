import DMFTFoundations

noncomputable section

namespace V0011Cert

open DMFTFoundations

theorem v0011_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau)
    ∧ (uD * aD + utau * atau =
        (1 / detH) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
    ∧ (dot3 N M Xhat
          { p_w := fun j => Xnext.p_w j - Xn.p_w j
            p_pi := fun j => Xnext.p_pi j - Xn.p_pi j
            p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
        - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
       dot3 N M Xhat
          { p_w := fun j =>
              Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j)
            p_pi := fun j =>
              Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j)
            p_mu := fun j =>
              Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }) := by
  dsimp only
  have h17 :=
    eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  rcases h17 with ⟨_, hlin, hquad⟩
  have hpos :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (1 / (Hdd * Htt - Hdt ^ 2)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
    field_simp [hdet] at hquad
    field_simp [hdet]
    nlinarith [hquad]
  constructor
  · exact hlin
  constructor
  · exact hpos
  · exact eq19_post_hst_linear_response_phase_grouping
      N M Xn Xnext Xhat Drift xi_step

end V0011Cert
