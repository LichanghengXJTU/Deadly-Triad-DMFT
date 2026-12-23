import DMFTFoundations

noncomputable section

namespace V0258Cert

open DMFTFoundations

theorem v0258_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (p : Param3)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q p.p_w = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
       Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
         ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
       Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
       yD * uD + ytau * utau) ∧
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
       utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
       (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
         (Hdd * Htt - Hdt ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => p.p_w q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => p.p_w q * ind_state q s * z_next q i)) =
       sumN Q (fun q => p.p_w q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => p.p_w q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => p.p_w q * (z_next q i * z_next q k))) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  rcases h17 with ⟨_, hcross17, hsq17⟩
  have hquad :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2) := by
    calc
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          = (-2 : ℝ) * (-(1 / 2 : ℝ) *
              (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
                utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
            rw [← mul_assoc,
              show (-2 : ℝ) * (-(1 / 2 : ℝ)) = (1 : ℝ) by norm_num,
              one_mul]
      _ = (-2 : ℝ) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
            (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
            rw [hsq17]
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
            (Hdd * Htt - Hdt ^ 2) := by
            field_simp [hdet] <;> ring
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt p.p_w ind_state z_next i k hw hind
  rcases h46 with ⟨h_mass, h_moment, h_pair⟩
  exact ⟨hcross17, hquad, h_mass, h_moment, h_pair⟩

end V0258Cert
