import DMFTFoundations

noncomputable section

namespace V0121Cert

open DMFTFoundations

theorem v0121_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * aD + Hdt * atau = uD) ∧
    (Hdt * aD + Htt * atau = utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  dsimp only
  have h17D := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 1 0 hdet
  have h17T := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 0 1 hdet
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i k hw hind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only at h17D
    simpa only [mul_one, mul_zero, zero_mul, zero_add, one_mul, add_zero] using h17D.2.1
  · dsimp only at h17T
    simpa only [mul_one, mul_zero, zero_mul, zero_add, one_mul, add_zero] using h17T.2.1
  · dsimp only at h17D
    simpa only [mul_one, mul_zero, zero_mul, zero_add, one_mul, add_zero] using h17D.2.2
  · exact h46.1
  · exact h46.2.1
  · exact h46.2.2

end V0121Cert

end
