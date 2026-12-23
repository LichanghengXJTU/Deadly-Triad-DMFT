import DMFTFoundations

noncomputable section

namespace V0253Cert

open DMFTFoundations

theorem v0253_ngq_step08_functional_measure_pushforward
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdetpos : 0 < Hdd * Htt - Hdt ^ 2)
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (p : Param3) :
    let detH : ℝ := Hdd * Htt - Hdt ^ 2
    let aD : ℝ := (Htt * uD - Hdt * utau) / detH
    let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH
    (uD * aD + utau * atau =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
     (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
       sumN Q (fun q => wq q * z_next q i) ∧
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  let detH : ℝ := Hdd * Htt - Hdt ^ 2
  let aD : ℝ := (Htt * uD - Hdt * utau) / detH
  let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH
  have hdet : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdetpos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  have hquad : uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH := by
    dsimp [aD, atau, detH]
    field_simp [hdet]
    ring
  have hlin : Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau := by
    simpa [detH, aD, atau] using h17.2.1
  have hexp : -(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
    simpa [detH, aD, atau] using h17.2.2
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  exact ⟨hquad, hlin, hexp, h46.1, h46.2.1, h46.2.2⟩

end V0253Cert
