import DMFTFoundations

noncomputable section

namespace V0099Cert

open DMFTFoundations

theorem v0099_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (i k : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (uD * aD + utau * atau =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  dsimp only
  let detH := Hdd * Htt - Hdt ^ 2
  let aD := (Htt * uD - Hdt * utau) / detH
  let atau := (-Hdt * uD + Hdd * utau) / detH
  have hdet' : detH ≠ 0 := hdet
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau uD utau hdet
  dsimp only at h17
  have h3 := h17.2.2
  have hX : uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH := by
    have h3' := congrArg (fun t : ℝ => (-2 : ℝ) * t) h3
    calc
      uD * aD + utau * atau =
          (-2 : ℝ) * (-(1 / 2) * (uD * aD + utau * atau)) := by ring
      _ = (-2 : ℝ) *
          (-(1 / (2 * detH)) *
            (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := h3'
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH := by
        field_simp [hdet']
        ring
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  exact ⟨hX, h46.1, h46.2.1, h46.2.2⟩

end V0099Cert

end
