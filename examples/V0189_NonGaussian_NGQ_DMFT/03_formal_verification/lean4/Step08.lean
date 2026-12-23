import DMFTFoundations

noncomputable section

namespace V0189Cert

open DMFTFoundations

theorem v0189_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (p : Param3) (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec) (i k : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hw : sumN Q p.p_w = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
          ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
        Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) *
        (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => p.p_w q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => p.p_w q * ind_state q s * z_next q i)) =
      sumN Q (fun q => p.p_w q * z_next q i)) ∧
    (sumN S_cnt
        (fun s => sumN Q (fun q => p.p_w q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => p.p_w q * (z_next q i * z_next q k))) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt p.p_w ind_state z_next i k hw hind
  refine ⟨h17.2.1, h17.2.2, ?_, h46.1, h46.2.1, h46.2.2⟩
  field_simp [hdet]
  ring

end V0189Cert

end
