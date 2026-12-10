import DMFTFoundations

noncomputable section

namespace V0007Cert

open DMFTFoundations

theorem v0007_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3) :
    let detH : ℝ := Hdd * Htt - Hdt ^ 2
    let aD : ℝ := (Htt * uD - Hdt * utau) / detH
    let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH
    (uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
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
  dsimp only
  have hD : Hdd * Htt - Hdt ^ 2 ≠ 0 := hdet
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have h2D : (2 : ℝ) * (Hdd * Htt - Hdt ^ 2) ≠ 0 :=
    mul_ne_zero htwo hD
  have hfirst :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2) := by
    field_simp [hD] <;> ring
  have hhalf :
      -(1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
            utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
    rw [hfirst]
    field_simp [hD, h2D, htwo] <;> ring
  refine ⟨hfirst, hhalf, ?_⟩
  exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step

end V0007Cert
