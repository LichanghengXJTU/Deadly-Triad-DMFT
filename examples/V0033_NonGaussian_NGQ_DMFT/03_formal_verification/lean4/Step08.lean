import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hHdd : 0 < Hdd) (hdetpos : 0 < Hdd * Htt - Hdt ^ 2)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (p : Param3) :
    let detH : ℝ := Hdd * Htt - Hdt ^ 2;
    let aD : ℝ := (Htt * uD - Hdt * utau) / detH;
    let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH;
    let num : ℝ := Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2;
    (uD * aD + utau * atau = num / detH) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  dsimp only
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdetpos
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  have h17_bundle := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau 0 0 hdet_ne
  have h17_third := h17_bundle.2.2
  constructor
  · field_simp [hdet_ne] at h17_third ⊢
    ring
  · constructor
    · exact h46.1
    · constructor
      · exact h46.2.1
      · exact h46.2.2

end V0033Cert
