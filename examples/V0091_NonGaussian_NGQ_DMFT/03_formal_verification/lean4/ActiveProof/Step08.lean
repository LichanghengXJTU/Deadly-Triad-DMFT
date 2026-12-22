import DMFTFoundations

noncomputable section

namespace V0091Cert

open DMFTFoundations

theorem v0091_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (i k : ℕ) (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0) :
    let detH := Hdd * Htt - Hdt ^ 2;
    let aD := (Htt * uD - Hdt * utau) / detH;
    let atau := (-Hdt * uD + Hdd * utau) / detH;
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
        = yD * uD + ytau * utau)
      ∧ (uD * aD + utau * atau
        = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH)
      ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1
      ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i))
          = sumN Q (fun q => wq q * z_next q i)
      ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k)))
          = sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  let detH := Hdd * Htt - Hdt ^ 2
  let aD := (Htt * uD - Hdt * utau) / detH
  let atau := (-Hdt * uD + Hdd * utau) / detH
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau hdet
  have h46 := eq46_functional_particle_pushforward_conservation Q S_cnt wq ind_state z_next i k hw hind
  dsimp only at h17
  have hcomp : Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
      = yD * uD + ytau * utau := by
    dsimp only [detH, aD, atau]
    exact h17.2.1
  have hquad : uD * aD + utau * atau
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH := by
    dsimp only [detH, aD, atau]
    field_simp [hdet]
    ring
  exact And.intro hcomp
    (And.intro hquad
      (And.intro h46.1
        (And.intro h46.2.1 h46.2.2)))

end V0091Cert
