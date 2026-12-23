import DMFTFoundations

noncomputable section

namespace V0259Cert

open DMFTFoundations

theorem v0259_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (Hdd Hdt Htt uD utau yD ytau : ℝ) (i k : ℕ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau = yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) = -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (Real.exp (-(1 / 2) * (uD * aD + utau * atau)) =
      Real.exp (-(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i) ∧
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau hdet
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i k hw hind
  constructor
  · exact h17.2.1
  constructor
  · exact h17.2.2
  constructor
  · exact congrArg Real.exp h17.2.2
  · exact h46

end V0259Cert
