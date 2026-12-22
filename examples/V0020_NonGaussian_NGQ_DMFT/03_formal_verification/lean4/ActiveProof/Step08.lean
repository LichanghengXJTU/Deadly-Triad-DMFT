import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step08_functional_measure_pushforward
    (active : Param3) (Q S_cnt : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hdet_pos : 0 < Hdd * Htt - Hdt ^ 2)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2;
    let aD := (Htt * uD - Hdt * utau) / detH;
    let atau := (-Hdt * uD + Hdd * utau) / detH;
    (uD * aD + utau * atau =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdet_pos
  have h17 :=
    eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau (0 : ℝ) (0 : ℝ) hdet_ne
  have h46 :=
    eq46_functional_particle_pushforward_conservation
      Q S_cnt wq ind_state z_next i k hw hind
  dsimp only at h17
  dsimp only
  refine ⟨?_, h46.1, h46.2.1, h46.2.2⟩
  let d : ℝ := Hdd * Htt - Hdt ^ 2
  let X : ℝ := uD * ((Htt * uD - Hdt * utau) / d) +
    utau * ((-Hdt * uD + Hdd * utau) / d)
  let Y : ℝ := Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2
  have hd : d ≠ 0 := by
    simpa [d] using hdet_ne
  have hEq : (-(1 / 2 : ℝ)) * X = (-(1 / (2 * d))) * Y := by
    dsimp [X, Y, d]
    exact h17.2.2
  have hXY : X = Y / d := by
    calc
      X = (-2 : ℝ) * ((-(1 / 2 : ℝ)) * X) := by ring
      _ = (-2 : ℝ) * ((-(1 / (2 * d))) * Y) := by rw [hEq]
      _ = Y / d := by
        have hd2 : (2 : ℝ) * d ≠ 0 := mul_ne_zero (by norm_num) hd
        field_simp [hd, hd2] <;> ring
  simpa [X, Y, d] using hXY

end V0020Cert
