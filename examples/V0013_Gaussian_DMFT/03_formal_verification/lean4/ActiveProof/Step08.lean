import DMFTFoundations

noncomputable section

namespace V0013Cert

open DMFTFoundations

theorem v0013_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3) :
    (let detH : ℝ := Hdd * Htt - Hdt ^ 2
     let aD : ℝ := (Htt * uD - Hdt * utau) / detH
     let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH
     (Hdd * aD + Hdt * atau = uD) ∧
     (Hdt * aD + Htt * atau = utau) ∧
     (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
    ∧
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
  · dsimp only
    constructor
    · field_simp [hdet]
      ring
    · constructor
      · field_simp [hdet]
        ring
      · have hdet2 : (2 : ℝ) * (Hdd * Htt - Hdt ^ 2) ≠ 0 := by
          exact mul_ne_zero (by norm_num) hdet
        field_simp [hdet, hdet2]
        ring
  · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0013Cert
