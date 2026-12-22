import DMFTFoundations

noncomputable section

namespace V0004Cert

open DMFTFoundations

theorem v0004_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hHpos : 0 < Hdd * Htt - Hdt ^ 2)
    (N M D4 : ℕ)
    (Xn Xnext Xhat Drift xi_step : Param4) :
    (0 < Hdd * Htt - Hdt ^ 2) ∧
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
          ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
        Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        yD * uD + ytau * utau) ∧
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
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
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hHpos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet_ne
  dsimp only at h17
  obtain ⟨_, hlin, _hquad⟩ := h17
  refine ⟨hHpos, ?_, ?_, ?_⟩
  · exact hlin
  · field_simp [hdet_ne]
    ring
  · exact eq42_post_hst_4sec_phase_grouping N M D4 Xn Xnext Xhat Drift xi_step

end V0004Cert
