import DMFTFoundations

noncomputable section

namespace V0197Cert

open DMFTFoundations

theorem v0197_ngq_step08_functional_measure_pushforward
    (S Q : ℕ)
    (P : Param4)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hpos : Hdd * Htt - Hdt ^ 2 > 0)
    (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec)
    (i k : ℕ)
    (hw : sumN Q P.p4_aux = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) ∧
    (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S (fun s => sumN Q (fun q => P.p4_aux q * ind_state q s)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => P.p4_aux q * ind_state q s * z_next q i)) =
      sumN Q (fun q => P.p4_aux q * z_next q i)) ∧
    (sumN S (fun s =>
        sumN Q (fun q => P.p4_aux q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => P.p4_aux q * (z_next q i * z_next q k))) := by
  have h_quad :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
    field_simp [hdet]
    ring
  have h_exp :
      (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
    have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau 0 0 hdet
    dsimp only at h17
    exact h17.2.2
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S P.p4_aux ind_state z_next i k hw hind
  refine ⟨h_quad, h_exp, h46.1, h46.2.1, h46.2.2⟩

end V0197Cert
