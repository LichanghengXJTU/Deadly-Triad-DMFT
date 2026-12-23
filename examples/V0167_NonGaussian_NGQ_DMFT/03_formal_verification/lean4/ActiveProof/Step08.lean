import DMFTFoundations

noncomputable section

namespace V0167Cert

open DMFTFoundations

theorem v0167_ngq_step08_functional_measure_pushforward
    (Q S : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec) (i k : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hpos : Hdd * Htt - Hdt ^ 2 > 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) ∧
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
          ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
        Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S (fun s =>
        sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  have hdet : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hpos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau yD ytau hdet
  have h46 := eq46_functional_particle_pushforward_conservation
      Q S wq ind_state z_next i k hw hind
  dsimp only at h17
  have hdir :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
    calc
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          = (-2 : ℝ) * (-(1 / 2) *
              (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
               utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
                ring
      _ = (-2 : ℝ) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
              (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
                rw [h17.2.2]
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
            (Hdd * Htt - Hdt ^ 2) := by
                field_simp [hdet] <;> ring
  exact ⟨hdir, h17.2.1, h17.2.2, h46.1, h46.2.1, h46.2.2⟩

end V0167Cert
