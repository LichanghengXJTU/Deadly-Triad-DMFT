import DMFTFoundations

noncomputable section

namespace V0182Cert

open DMFTFoundations

theorem v0182_ngq_step08_functional_measure_pushforward
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (Q S_cnt : ℕ) (wq : Vec)
    (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
        + Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
          + ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)))
        + Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
      = yD * uD + ytau * utau ∧
    (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
        + utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
      = -(1 / (2 * (Hdd * Htt - Hdt ^ 2)))
          * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i))
      = sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k)))
      = sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau hdet
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i k hw hind
  dsimp only at h17
  exact ⟨h17.2.1, ⟨h17.2.2, ⟨h46.1, ⟨h46.2.1, h46.2.2⟩⟩⟩⟩

end V0182Cert
