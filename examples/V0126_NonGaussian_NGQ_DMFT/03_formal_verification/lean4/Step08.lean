import DMFTFoundations

noncomputable section

namespace V0126Cert

open DMFTFoundations

theorem v0126_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet_pos : 0 < Hdd * Htt - Hdt ^ 2)
    (wq : Vec)
    (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec)
    (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2))
    ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1)
    ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i))
    ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdet_pos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet_ne
  dsimp only at h17
  have hquad :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
    have hq := h17.2.2
    field_simp [hdet_ne] at hq ⊢
    ring_nf
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  exact ⟨hquad, h46.1, h46.2.1, h46.2.2⟩

end V0126Cert

end
