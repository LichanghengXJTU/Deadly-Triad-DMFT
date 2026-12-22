import DMFTFoundations

noncomputable section

namespace V0101Cert

open DMFTFoundations

theorem v0101_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (let detH := Hdd * Htt - Hdt ^ 2;
     let aD := (Htt * uD - Hdt * utau) / detH;
     let atau := (-Hdt * uD + Hdd * utau) / detH;
     Hdd * aD + Hdt * atau = uD ∧
     Hdt * aD + Htt * atau = utau ∧
     uD * aD + utau * atau =
       (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
       sumN Q (fun q => wq q * z_next q i) ∧
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  constructor
  · dsimp only
    have hx0 := eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau 1 0 hdet
    dsimp only at hx0
    rcases hx0 with ⟨_, hxlin, hxenergy⟩
    have hy0 := eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau 0 1 hdet
    dsimp only at hy0
    rcases hy0 with ⟨_, hylin, _⟩
    constructor
    · simpa using hxlin
    constructor
    · simpa using hylin
    · have hE :
        -(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
        simpa using hxenergy
      calc
        uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
            utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          = (-2 : ℝ) * (-(1 / 2) *
              (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
                utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
          field_simp [hdet] <;> ring
        _ = (-2 : ℝ) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
              (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
          rw [hE]
        _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
              (Hdd * Htt - Hdt ^ 2) := by
          field_simp [hdet] <;> ring
  · exact eq46_functional_particle_pushforward_conservation
      Q S_cnt wq ind_state z_next i k hw hind

end V0101Cert
