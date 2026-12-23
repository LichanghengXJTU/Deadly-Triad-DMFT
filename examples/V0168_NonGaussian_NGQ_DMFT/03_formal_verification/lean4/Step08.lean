import DMFTFoundations

noncomputable section

namespace V0168Cert

open DMFTFoundations

theorem v0168_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (P : Param4)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hpos : 0 < Hdd * Htt - Hdt ^ 2) :
    let detH := Hdd * Htt - Hdt ^ 2;
    let aD := (Htt * uD - Hdt * utau) / detH;
    let atau := (-Hdt * uD + Hdd * utau) / detH;
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q =>
          wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (sumN S_cnt (fun s => sumN Q (fun q =>
          wq q * ind_state q s *
            (P.p4_w i + P.p4_pi i + P.p4_mu i + P.p4_aux i))) =
        sumN Q (fun q => wq q *
            (P.p4_w i + P.p4_pi i + P.p4_mu i + P.p4_aux i))) := by
  dsimp only
  have hdet : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hpos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  dsimp only at h17
  have h_complete := h17.2.1
  have h_exp := h17.2.2
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  have h_mass := h46.1
  have h_first := h46.2.1
  have h_second := h46.2.2
  have h46P := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state
    (fun q j => P.p4_w j + P.p4_pi j + P.p4_mu j + P.p4_aux j) i k hw hind
  have h_P := h46P.2.1
  dsimp only at h_P
  exact ⟨h_complete, h_exp, h_mass, h_first, h_second, h_P⟩

end V0168Cert

end
