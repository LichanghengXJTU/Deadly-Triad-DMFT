import DMFTFoundations

noncomputable section
namespace V0231Cert
open DMFTFoundations

theorem v0231_ngq_step08_functional_measure_pushforward
    (Q S : ℕ) (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hH11 : 0 < Hdd)
    (hdetpos : 0 < Hdd * Htt - Hdt ^ 2)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdetpos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet_ne
  dsimp only at h17
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S wq ind_state z_next i k hw hind
  dsimp only
  refine ⟨?_, ?_, h46⟩
  · field_simp [hdet_ne]
    ring
  · exact h17.2.2

end V0231Cert
