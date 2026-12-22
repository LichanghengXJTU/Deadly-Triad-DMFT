import DMFTFoundations

noncomputable section

namespace V0125Cert

open DMFTFoundations

theorem v0125_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (i k : ℕ) :
    ((Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)
      = uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
        + utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
    ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1
    ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i))
        = sumN Q (fun q => wq q * z_next q i)
    ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k)))
        = sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  have h17 :=
    eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau 0 0 hdet
  dsimp only at h17
  have hquad := h17.2.2
  have h2D : (2 : ℝ) * (Hdd * Htt - Hdt ^ 2) ≠ 0 := by
    exact mul_ne_zero (by norm_num) hdet
  have hmain :
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2)
        = uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
          + utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) := by
    calc
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2)
          = (-2 : ℝ) *
              (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
                (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
              field_simp [hdet, h2D]
              ring
      _ = (-2 : ℝ) *
            (-(1 / 2) *
              (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
               + utau * ((-Hdt * uD + Hdd * utau) /
                   (Hdd * Htt - Hdt ^ 2)))) := by
            rw [← hquad]
      _ = uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
          + utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) := by
            have hcoef : (-2 : ℝ) * (-(1 / 2 : ℝ)) = 1 := by norm_num
            rw [← mul_assoc, hcoef, one_mul]
  have h46 :=
    eq46_functional_particle_pushforward_conservation
      Q S_cnt wq ind_state z_next i k hw hind
  exact ⟨hmain, h46⟩

end V0125Cert
