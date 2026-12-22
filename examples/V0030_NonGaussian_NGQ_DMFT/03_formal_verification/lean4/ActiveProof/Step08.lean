import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step08_functional_measure_pushforward
    (Q S N : ℕ) (wq : Vec) (K : ℕ → ℕ → ℝ)
    (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdetpos : 0 < Hdd * Htt - Hdt ^ 2)
    (hw : sumN Q wq = 1)
    (hKcol : ∀ q, q < Q → sumN Q (fun r => K r q) = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1)
    (i k : ℕ) :
    let detH : ℝ := Hdd * Htt - Hdt ^ 2;
    let aD : ℝ := (Htt * uD - Hdt * utau) / detH;
    let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH;
    (uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (sumN Q (fun r => sumN Q (fun q => wq q * K r q)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s *
        (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (sumN N (fun j => sumN S (fun s => sumN Q (fun q =>
        wq q * ind_state q s * (z_next q j * z_next q j)))) =
      sumN N (fun j => sumN Q (fun q =>
        wq q * (z_next q j * z_next q j)))) := by
  dsimp only
  have hdetne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdetpos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdetne
  dsimp only at h17
  have hqform :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
    field_simp [hdetne]
    ring
  have hlin :
      Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
            ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
          Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        yD * uD + ytau * utau := by
    exact h17.2.1
  have hmass :
      sumN Q (fun r => sumN Q (fun q => wq q * K r q)) = 1 := by
    have hswap :
        sumN Q (fun r => sumN Q (fun q => wq q * K r q)) =
          sumN Q (fun q => sumN Q (fun r => wq q * K r q)) := by
      exact sumN_comm Q Q (fun r q => wq q * K r q)
    calc
      sumN Q (fun r => sumN Q (fun q => wq q * K r q))
          = sumN Q (fun q => sumN Q (fun r => wq q * K r q)) := hswap
      _ = sumN Q (fun q => wq q * sumN Q (fun r => K r q)) := by
            apply sumN_ext
            intro q hq
            exact sumN_scale_l Q (wq q) (fun r => K r q)
      _ = sumN Q (fun q => wq q) := by
            apply sumN_ext
            intro q hq
            rw [hKcol q hq, mul_one]
      _ = 1 := hw
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S wq ind_state z_next i k hw hind
  have htrace :
      sumN N (fun j => sumN S (fun s => sumN Q (fun q =>
          wq q * ind_state q s * (z_next q j * z_next q j)))) =
        sumN N (fun j => sumN Q (fun q =>
          wq q * (z_next q j * z_next q j))) := by
    apply sumN_ext
    intro j hj
    have h46j := eq46_functional_particle_pushforward_conservation
      Q S wq ind_state z_next j j hw hind
    exact h46j.2.2
  constructor
  · exact hqform
  constructor
  · exact hlin
  constructor
  · exact hmass
  constructor
  · exact h46.1
  constructor
  · exact h46.2.1
  constructor
  · exact h46.2.2
  · exact htrace

end V0030Cert
