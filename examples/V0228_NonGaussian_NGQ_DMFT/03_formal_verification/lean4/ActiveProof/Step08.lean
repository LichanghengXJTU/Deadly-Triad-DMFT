import DMFTFoundations

noncomputable section

namespace V0228Cert

open DMFTFoundations

theorem v0228_ngq_step08_functional_measure_pushforward
    (H11 H12 H22 uD utau yD ytau : ℝ)
    (hdet : H11 * H22 - H12 ^ 2 ≠ 0)
    (Q S : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1)
    (i k : ℕ) :
    (H11 * yD * ((H22 * uD - H12 * utau) / (H11 * H22 - H12 ^ 2)) +
        H12 * (yD * ((-H12 * uD + H11 * utau) / (H11 * H22 - H12 ^ 2)) +
          ytau * ((H22 * uD - H12 * utau) / (H11 * H22 - H12 ^ 2))) +
        H22 * ytau * ((-H12 * uD + H11 * utau) / (H11 * H22 - H12 ^ 2))
      = yD * uD + ytau * utau) ∧
    (uD * ((H22 * uD - H12 * utau) / (H11 * H22 - H12 ^ 2)) +
        utau * ((-H12 * uD + H11 * utau) / (H11 * H22 - H12 ^ 2))
      = (H22 * uD ^ 2 - 2 * H12 * uD * utau + H11 * utau ^ 2) /
        (H11 * H22 - H12 ^ 2)) ∧
    sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S (fun s => sumN Q (fun q => wq q * ind_state q s *
        (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    H11 H12 H22 uD utau yD ytau hdet
  have hbil :
      H11 * yD * ((H22 * uD - H12 * utau) / (H11 * H22 - H12 ^ 2)) +
          H12 * (yD * ((-H12 * uD + H11 * utau) / (H11 * H22 - H12 ^ 2)) +
            ytau * ((H22 * uD - H12 * utau) / (H11 * H22 - H12 ^ 2))) +
          H22 * ytau * ((-H12 * uD + H11 * utau) / (H11 * H22 - H12 ^ 2))
        = yD * uD + ytau * utau := by
    field_simp [hdet]
    ring
  have hquad :
      uD * ((H22 * uD - H12 * utau) / (H11 * H22 - H12 ^ 2)) +
          utau * ((-H12 * uD + H11 * utau) / (H11 * H22 - H12 ^ 2))
        = (H22 * uD ^ 2 - 2 * H12 * uD * utau + H11 * utau ^ 2) /
          (H11 * H22 - H12 ^ 2) := by
    field_simp [hdet]
    ring
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S wq ind_state z_next i k hw hind
  rcases h46 with ⟨hmass, hmean, hcov⟩
  exact ⟨hbil, hquad, hmass, hmean, hcov⟩

end V0228Cert
