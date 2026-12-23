import DMFTFoundations

noncomputable section

namespace V0242Cert

open DMFTFoundations

theorem v0242_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt vD vtau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * vD - Hdt * vtau) / detH
    let atau := (-Hdt * vD + Hdd * vtau) / detH
    (aD * vD + atau * vtau =
        (Htt * vD ^ 2 - 2 * Hdt * vD * vtau + Hdd * vtau ^ 2) / detH) ∧
    (Hdd * vD * aD + Hdt * (vD * atau + vtau * aD) + Htt * vtau * atau =
        vD * vD + vtau * vtau) ∧
    dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
    dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j)
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j)
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) } := by
  dsimp only
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt vD vtau vD vtau hdet
  dsimp only at h17
  constructor
  · field_simp [hdet]
    ring
  · constructor
    · exact h17.2.1
    · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0242Cert

end
