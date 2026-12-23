import DMFTFoundations

noncomputable section

namespace V0190Cert

open DMFTFoundations

theorem v0190_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (Hdd Hdt Htt uD utau : ℝ)
    (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (hHdd : 0 < Hdd)
    (hdetpos : 0 < Hdd * Htt - Hdt ^ 2) :
    (Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
      + Hdt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = uD) ∧
    (Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
      + Htt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = utau) ∧
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
      + utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / (Hdd * Htt - Hdt ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i))
      = sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k)))
      = sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  have hdetne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdetpos
  have h17a := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau 1 0 hdetne
  have h17b := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau 0 1 hdetne
  dsimp only at h17a
  dsimp only at h17b
  have hlin1 :
      Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
        + Hdt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = uD := by
    simpa using h17a.2.1
  have hlin2 :
      Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
        + Htt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = utau := by
    simpa using h17b.2.1
  have hquad :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
        + utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
        = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
          / (Hdd * Htt - Hdt ^ 2) := by
    field_simp [hdetne]
    ring
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  exact ⟨hlin1, hlin2, hquad, h46.1, h46.2.1, h46.2.2⟩

end V0190Cert
