import DMFTFoundations

noncomputable section

namespace V0230Cert

open DMFTFoundations

theorem v0230_ngq_step08_functional_measure_pushforward
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (Q S i k : ℕ)
    (p : Param3)
    (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec)
    (hdet : 0 < Hdd * Htt - Hdt ^ 2)
    (hw : sumN Q p.p_w = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (sumN S (fun s => sumN Q (fun q => p.p_w q * ind_state q s)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => p.p_w q * ind_state q s * z_next q i)) =
      sumN Q (fun q => p.p_w q * z_next q i)) ∧
    (sumN S (fun s => sumN Q (fun q => p.p_w q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => p.p_w q * (z_next q i * z_next q k))) := by
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdet
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet_ne
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S p.p_w ind_state z_next i k hw hind
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hdet_ne]
    ring
  · exact h17.2.1
  · exact h46.1
  · exact h46.2.1
  · exact h46.2.2

end V0230Cert
