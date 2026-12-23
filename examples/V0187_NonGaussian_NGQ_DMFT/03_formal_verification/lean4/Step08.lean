import DMFTFoundations

noncomputable section

namespace V0187Cert

open DMFTFoundations

theorem v0187_ngq_step08_functional_measure_pushforward
    (Q S : ℕ) (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (p : Param3) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hHdd : 0 < Hdd)
    (hdet_pos : 0 < Hdd * Htt - Hdt ^ 2)
    (hw : sumN Q p.p_w = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2;
    let aD := (Htt * uD - Hdt * utau) / detH;
    let atau := (-Hdt * uD + Hdd * utau) / detH;
    0 < Hdd ∧ 0 < detH ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S (fun s => sumN Q (fun q => p.p_w q * ind_state q s)) = 1 ∧
    sumN S (fun s => sumN Q (fun q => p.p_w q * ind_state q s * z_next q i)) =
      sumN Q (fun q => p.p_w q * z_next q i) ∧
    sumN S
        (fun s => sumN Q
          (fun q => p.p_w q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => p.p_w q * (z_next q i * z_next q k)) := by
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := by
    intro hzero
    linarith
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet_ne
  dsimp only at h17
  obtain ⟨_, h17lin, h17quad⟩ := h17
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S p.p_w ind_state z_next i k hw hind
  obtain ⟨h46mass, h46first, h46second⟩ := h46
  dsimp only
  exact ⟨hHdd, hdet_pos, h17lin, h17quad, h46mass, h46first, h46second⟩

end V0187Cert

end
