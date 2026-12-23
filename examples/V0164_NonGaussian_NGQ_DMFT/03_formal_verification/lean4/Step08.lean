import DMFTFoundations

noncomputable section

namespace V0164Cert

open DMFTFoundations

theorem v0164_ngq_step08_functional_measure_pushforward
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Q S_cnt : ℕ) (P3 : Param3) (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec) (i k : ℕ)
    (hP : sumN Q P3.p_mu = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
        ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
      Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
      = yD * uD + ytau * utau) ∧
    (-(1 / 2) *
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
      = -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S_cnt (fun s => sumN Q (fun q => P3.p_mu q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => P3.p_mu q * ind_state q s * z_next q i))
      = sumN Q (fun q => P3.p_mu q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => P3.p_mu q * ind_state q s * (z_next q i * z_next q k)))
      = sumN Q (fun q => P3.p_mu q * (z_next q i * z_next q k)) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  dsimp at h17
  rcases h17 with ⟨h_quad_full, h_linear, h_quad_reduced⟩
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt P3.p_mu ind_state z_next i k hP hind
  rcases h46 with ⟨h_mass, h_first, h_second⟩
  exact ⟨h_linear, h_quad_reduced, h_mass, h_first, h_second⟩

end V0164Cert
