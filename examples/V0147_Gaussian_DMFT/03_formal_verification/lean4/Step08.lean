import DMFTFoundations

noncomputable section

namespace V0147Cert

open DMFTFoundations

theorem v0147_step08_dual_hst_and_langevin_grouping
    (N M D4 : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param4) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2)) ∧
    (dot4 N M D4 Xhat
        { p4_w := fun j => Xnext.p4_w j - Xn.p4_w j,
          p4_pi := fun j => Xnext.p4_pi j - Xn.p4_pi j,
          p4_mu := fun j => Xnext.p4_mu j - Xn.p4_mu j,
          p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
      - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
      dot4 N M D4 Xhat
        { p4_w := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j),
          p4_pi := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j),
          p4_mu := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j),
          p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) }) := by
  constructor
  · have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
        Hdd Hdt Htt uD utau 0 0 hdet
    dsimp only at h17
    have hquad := h17.2.2
    have hleft :
        (-2) * (-(1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
           utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))))
        = uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) := by
      ring
    have hright :
        (-2) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
        = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
      field_simp [hdet] <;> ring
    calc
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          = (-2) * (-(1 / 2) *
              (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
               utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := hleft.symm
      _ = (-2) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
              (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) :=
            congrArg (fun z : ℝ => (-2) * z) hquad
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
            (Hdd * Htt - Hdt ^ 2) := hright
  · exact eq42_post_hst_4sec_phase_grouping N M D4 Xn Xnext Xhat Drift xi_step

end V0147Cert
