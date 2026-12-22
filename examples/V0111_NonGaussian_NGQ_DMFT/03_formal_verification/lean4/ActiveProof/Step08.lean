import DMFTFoundations

noncomputable section

namespace V0111Cert

open DMFTFoundations

theorem v0111_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (P : Param3)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q P.p_w = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2;
    let aD := (Htt * uD - Hdt * utau) / detH;
    let atau := (-Hdt * uD + Hdd * utau) / detH;
    (uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S_cnt (fun s => sumN Q (fun q => P.p_w q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => P.p_w q * ind_state q s * z_next q i)) =
      sumN Q (fun q => P.p_w q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => P.p_w q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => P.p_w q * (z_next q i * z_next q k)) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt P.p_w ind_state z_next i k hw hind
  dsimp only at h17 ⊢
  have hquad :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2) := by
    field_simp [hdet]
    ring
  exact ⟨hquad, h17.2.1, h17.2.2, h46.1, h46.2.1, h46.2.2⟩

end V0111Cert

end
