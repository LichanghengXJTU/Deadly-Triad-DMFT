import DMFTFoundations

noncomputable section

namespace V0123Cert

open DMFTFoundations

theorem v0123_ngq_step08_functional_measure_pushforward
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hpos : 0 < Hdd * Htt - Hdt ^ 2)
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  dsimp only
  have hdet : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hpos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  have hquad := h17.2.2
  have hlin := h17.2.1
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  exact And.intro hquad
    (And.intro hlin
      (And.intro h46.1
        (And.intro h46.2.1 h46.2.2)))

end V0123Cert
