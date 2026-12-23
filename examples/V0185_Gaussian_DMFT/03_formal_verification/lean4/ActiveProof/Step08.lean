import DMFTFoundations

noncomputable section

namespace V0185Cert

open DMFTFoundations

theorem v0185_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (X_n X_next X_hat drift zeta : Param3)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
     (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
       (Hdd * Htt - Hdt ^ 2))
    ∧
    (dot3 N M X_hat
        { p_w := fun j => X_next.p_w j - X_n.p_w j,
          p_pi := fun j => X_next.p_pi j - X_n.p_pi j,
          p_mu := fun j => X_next.p_mu j - X_n.p_mu j }
      - dot3 N M X_hat drift
      - dot3 N M X_hat zeta =
     dot3 N M X_hat
        { p_w := fun j => X_next.p_w j - (X_n.p_w j + drift.p_w j + zeta.p_w j),
          p_pi := fun j => X_next.p_pi j - (X_n.p_pi j + drift.p_pi j + zeta.p_pi j),
          p_mu := fun j => X_next.p_mu j - (X_n.p_mu j + drift.p_mu j + zeta.p_mu j) }) := by
  constructor
  · have h17 :=
      eq17_traj_2d_fourier_hst_completion_of_squares
        Hdd Hdt Htt uD utau 0 0 hdet
    dsimp only at h17
    have hhalf :
        -(1 / 2) *
            (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
             utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
          -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
            (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
      simpa using h17.2.2
    calc
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          = (-2) * (-(1 / 2) *
              (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
               utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
            ring
      _ = (-2) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
              (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
            rw [hhalf]
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
            (Hdd * Htt - Hdt ^ 2) := by
            field_simp [hdet] <;> ring
  · exact eq19_post_hst_linear_response_phase_grouping N M X_n X_next X_hat drift zeta

end V0185Cert
