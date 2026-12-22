import DMFTFoundations

noncomputable section

namespace V0045Cert

open DMFTFoundations

theorem v0045_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hpos : 0 < Hdd * Htt - Hdt ^ 2)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q =>
        wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  have hdet : Hdd * Htt - Hdt ^ 2 ≠ 0 := by
    intro hzero
    linarith
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau 0 0 hdet
  have hquad :
      -(1 / 2 : ℝ) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
            utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
    have h17' := h17
    dsimp only at h17'
    exact h17'.2.2
  have hHST :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
    calc
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          = (-2 : ℝ) *
              (-(1 / 2 : ℝ) *
                (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
                  utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
            ring
      _ = (-2 : ℝ) *
            (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
              (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
            rw [hquad]
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
            (Hdd * Htt - Hdt ^ 2) := by
            have h2 : (2 : ℝ) ≠ 0 := by norm_num
            have h2D : (2 : ℝ) * (Hdd * Htt - Hdt ^ 2) ≠ 0 :=
              mul_ne_zero h2 hdet
            field_simp [hdet, h2, h2D] <;> ring
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  constructor
  · exact hHST
  · constructor
    · exact h46.1
    · constructor
      · exact h46.2.1
      · exact h46.2.2

end V0045Cert

end
