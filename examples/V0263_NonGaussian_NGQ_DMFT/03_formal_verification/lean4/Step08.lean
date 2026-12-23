import DMFTFoundations

noncomputable section

namespace V0263Cert

open DMFTFoundations

theorem v0263_ngq_step08_functional_measure_pushforward
    (Q S : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet_pos : 0 < Hdd * Htt - Hdt ^ 2)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1)
    (p : Param4) (v : Vec) :
    let detH : ℝ := Hdd * Htt - Hdt ^ 2
    let aD : ℝ := (Htt * uD - Hdt * utau) / detH
    let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (dot S (fun j => p.p4_w j + p.p4_pi j + p.p4_mu j + p.p4_aux j) v =
      dot S p.p4_w v + dot S p.p4_pi v + dot S p.p4_mu v + dot S p.p4_aux v) := by
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdet_pos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet_ne
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S wq ind_state z_next i k hw hind
  have hdot :
      dot S (fun j => p.p4_w j + p.p4_pi j + p.p4_mu j + p.p4_aux j) v =
        dot S p.p4_w v + dot S p.p4_pi v + dot S p.p4_mu v + dot S p.p4_aux v := by
    rw [dot_add_l, dot_add_l, dot_add_l]
  dsimp only at h17
  exact ⟨h17.2.1, h17.2.2, h46.1, h46.2.1, h46.2.2, hdot⟩

end V0263Cert
