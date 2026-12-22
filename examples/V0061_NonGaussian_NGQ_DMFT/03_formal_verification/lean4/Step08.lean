import DMFTFoundations

noncomputable section

namespace V0061Cert

open DMFTFoundations

theorem v0061_ngq_step08_functional_measure_pushforward
    (N Q S_cnt i k : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (zbar : Vec)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (p4 : Param4) (v4 : Vec) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (dot N (fun j => p4.p4_w j + p4.p4_pi j + p4.p4_mu j + p4.p4_aux j) v4 =
        dot N p4.p4_w v4 + dot N p4.p4_pi v4 + dot N p4.p4_mu v4 + dot N p4.p4_aux v4) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (uD * aD + utau * atau =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s *
        ((z_next q i - zbar i) * (z_next q k - zbar k)))) =
        sumN Q (fun q => wq q * ((z_next q i - zbar i) * (z_next q k - zbar k)))) := by
  dsimp only
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i k hw hind
  have h46c := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state
    (fun q j => z_next q j - zbar j) i k hw hind
  refine ⟨?_, h17.2.1, h17.2.2, ?_, h46.1, h46.2.1, h46.2.2, h46c.2.2⟩
  · simp only [dot_add_l]
  · field_simp [hdet]
    ring

end V0061Cert
