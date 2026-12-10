import DMFTFoundations

noncomputable section

namespace V0006Cert

open DMFTFoundations

theorem v0006_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3) :
    (let detH := Hdd * Htt - Hdt ^ 2;
     let aD := (Htt * uD - Hdt * utau) / detH;
     let atau := (-Hdt * uD + Hdd * utau) / detH;
     Hdd * aD + Hdt * atau = uD ∧
       Hdt * aD + Htt * atau = utau ∧
       -(1 / 2) * (uD * aD + utau * atau) =
         -(1 / (2 * detH)) *
           (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }) := by
  have hD : Hdd * Htt - Hdt ^ 2 ≠ 0 := hdet
  have h2D : 2 * (Hdd * Htt - Hdt ^ 2) ≠ 0 := by
    exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hD
  constructor
  · dsimp only
    constructor
    · field_simp [hD]
      ring
    · constructor
      · field_simp [hD]
        ring
      · field_simp [hD, h2D]
        ring
  · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0006Cert
