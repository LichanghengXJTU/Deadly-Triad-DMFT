import DMFTFoundations

noncomputable section

namespace V0008Cert

open DMFTFoundations

theorem v0008_step08_dual_hst_and_langevin_grouping
    (N M : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3) :
    let detH : ℝ := Hdd * Htt - Hdt ^ 2
    let Cdd : ℝ := Htt / detH
    let Cdt : ℝ := -Hdt / detH
    let Ctt : ℝ := Hdd / detH
    (Cdd * Hdd + Cdt * Hdt = 1 ∧
     Cdd * Hdt + Cdt * Htt = 0 ∧
     Cdt * Hdd + Ctt * Hdt = 0 ∧
     Cdt * Hdt + Ctt * Htt = 1) ∧
    ((Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH =
      Cdd * uD ^ 2 + 2 * Cdt * uD * utau + Ctt * utau ^ 2) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift
      - dot3 N M Xhat xi_step =
     dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }) := by
  dsimp only
  constructor
  · constructor
    · field_simp [hdet] <;> ring
    · constructor
      · field_simp [hdet] <;> ring
      · constructor
        · field_simp [hdet] <;> ring
        · field_simp [hdet] <;> ring
  · constructor
    · field_simp [hdet] <;> ring
    · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0008Cert
