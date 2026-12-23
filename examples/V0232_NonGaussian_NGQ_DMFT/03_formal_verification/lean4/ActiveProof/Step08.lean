import DMFTFoundations

noncomputable section

namespace V0232Cert

open DMFTFoundations

theorem v0232_ngq_step08_functional_measure_pushforward
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Q S_cnt : ℕ) (p : Param3)
    (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q p.p_w = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (uD * aD + utau * atau =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S_cnt (fun s => sumN Q (fun q => p.p_w q * ind_state q s)) = 1 ∧
    sumN S_cnt
        (fun s => sumN Q (fun q =>
          p.p_w q * ind_state q s * z_next q i)) =
      sumN Q (fun q => p.p_w q * z_next q i) ∧
    sumN S_cnt
        (fun s => sumN Q (fun q =>
          p.p_w q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => p.p_w q * (z_next q i * z_next q k)) := by
  dsimp only
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau 0 0 hdet
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt p.p_w ind_state z_next i k hw hind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hdet]
    ring
  · exact h17.2.2
  · exact h46.1
  · exact h46.2.1
  · exact h46.2.2

end V0232Cert

end
