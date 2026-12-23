import DMFTFoundations

noncomputable section

namespace V0165Cert
open DMFTFoundations

theorem v0165_ngq_step08_functional_measure_pushforward
    (N M B Q S_cnt : ℕ)
    (P : Param3)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
             ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
      Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
      = yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
                  utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
      = -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i))
      = sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k)))
      = sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (dot N (fun _ => 0) P.p_w = 0) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  have hlin := h17.2.1
  have hquad := h17.2.2
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  refine ⟨hlin, ?_⟩
  refine ⟨hquad, ?_⟩
  refine ⟨h46.1, ?_⟩
  refine ⟨h46.2.1, ?_⟩
  exact ⟨h46.2.2, dot_zero_l N P.p_w⟩

end V0165Cert
