import DMFTFoundations

noncomputable section

namespace V0079Cert

open DMFTFoundations

theorem v0079_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M D4 : ℕ) (Xn Xnext Xhat Drift xi_step : Param4) :
    (let detH := Hdd * Htt - Hdt ^ 2
     let aD := (Htt * uD - Hdt * utau) / detH
     let atau := (-Hdt * uD + Hdd * utau) / detH
     (-(1 / 2) * (uD * aD + utau * atau) =
       -(1 / (2 * detH)) *
         (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (dot4 N M D4 Xhat
        { p4_w := fun j => Xnext.p4_w j - Xn.p4_w j,
          p4_pi := fun j => Xnext.p4_pi j - Xn.p4_pi j,
          p4_mu := fun j => Xnext.p4_mu j - Xn.p4_mu j,
          p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
      - dot4 N M D4 Xhat Drift
      - dot4 N M D4 Xhat xi_step =
      dot4 N M D4 Xhat
        { p4_w := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j),
          p4_pi := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j),
          p4_mu := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j),
          p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) }) := by
  constructor
  · dsimp only
    have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau 0 0 hdet
    dsimp only at h17
    exact h17.2.2
  · exact eq42_post_hst_4sec_phase_grouping N M D4 Xn Xnext Xhat Drift xi_step

end V0079Cert

end
