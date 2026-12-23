import DMFTFoundations

noncomputable section

namespace V0237Cert

open DMFTFoundations

theorem v0237_step08_dual_hst_and_langevin_grouping
    (N M D4 : ℕ) (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param4) :
    let detH : ℝ := Hdd * Htt - Hdt ^ 2
    let aD : ℝ := (Htt * uD - Hdt * utau) / detH
    let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
      (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
      (dot4 N M D4 Xhat
          { p4_w := fun j => Xnext.p4_w j - Xn.p4_w j
            p4_pi := fun j => Xnext.p4_pi j - Xn.p4_pi j
            p4_mu := fun j => Xnext.p4_mu j - Xn.p4_mu j
            p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
        - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
        dot4 N M D4 Xhat
          { p4_w := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j)
            p4_pi := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j)
            p4_mu := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j)
            p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) })
    := by
  dsimp only
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  rcases h17 with ⟨_, hrest⟩
  rcases hrest with ⟨hquad, hcomp⟩
  exact And.intro hquad
    (And.intro hcomp
      (eq42_post_hst_4sec_phase_grouping N M D4 Xn Xnext Xhat Drift xi_step))

end V0237Cert
