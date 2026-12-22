import DMFTFoundations

noncomputable section

namespace V0060Cert

open DMFTFoundations

theorem v0060_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (i k : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    ((1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) =
      (1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 0 0 hdet
  dsimp only at h17
  rcases h17 with ⟨_, hBC⟩
  rcases hBC with ⟨_, hC⟩
  have hneg :
      -((1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
            utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) =
        -((1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
    simpa [neg_mul] using hC
  have hEq :
      (1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
            utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
    exact neg_inj.mp hneg
  have hst :
      (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) =
        (1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
            utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) := by
    exact hEq.symm
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i k hw hind
  exact ⟨hst, h46.1, h46.2.1, h46.2.2⟩

end V0060Cert
