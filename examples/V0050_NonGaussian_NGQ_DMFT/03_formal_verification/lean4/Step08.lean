import DMFTFoundations

noncomputable section

namespace V0050Cert

open DMFTFoundations

theorem v0050_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) +
      (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) =
    sumN Q (fun q => wq q * z_next q i) +
      (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau uD utau hdet
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i i hw hind
  have h17eq : -(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
    field_simp [hdet]
    ring
  calc
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) +
      (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) =
        sumN Q (fun q => wq q * z_next q i) +
      (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
      rw [h46.2.1]
    _ = sumN Q (fun q => wq q * z_next q i) +
      (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
      rw [h17eq]

end V0050Cert
