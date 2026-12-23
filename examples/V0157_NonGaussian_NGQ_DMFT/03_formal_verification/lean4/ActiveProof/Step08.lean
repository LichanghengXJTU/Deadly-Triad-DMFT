import DMFTFoundations

noncomputable section

namespace V0157Cert

open DMFTFoundations

theorem v0157_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (Hdd Hdt Htt uD utau : ℝ) (i k : ℕ)
    (hdet_pos : 0 < Hdd * Htt - Hdt ^ 2)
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
  have hdet : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdet_pos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 0 0 hdet
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i k hw hind
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hdet]
    ring
  · exact h46.1
  · exact h46.2.1
  · exact h46.2.2

end V0157Cert
