import DMFTFoundations

noncomputable section

namespace V0256Cert

open DMFTFoundations

def Step08_z (S : ℕ) (p : Param3) (F : ℝ) : Vec :=
  fun i =>
    if i < S then p.p_w i
    else if i < 2 * S then p.p_pi (i - S)
    else if i < 3 * S then p.p_mu (i - 2 * S)
    else if i = 3 * S then F
    else 0

theorem v0256_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ)
    (p_next : ℕ → Param3) (F_next : ℕ → ℝ) (i k : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdetpos : 0 < Hdd * Htt - Hdt ^ 2)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    let z_next : ℕ → Vec := fun q => Step08_z S_cnt (p_next q) (F_next q)
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (uD * aD + utau * atau =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt
      (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt
      (fun s => sumN Q
        (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k)) := by
  have hdetraw : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdetpos
  have h17 :=
    eq17_traj_2d_fourier_hst_completion_of_squares
      Hdd Hdt Htt uD utau yD ytau hdetraw
  have h46 :=
    eq46_functional_particle_pushforward_conservation
      Q S_cnt wq ind_state
      (fun q => Step08_z S_cnt (p_next q) (F_next q)) i k hw hind
  dsimp only at h17
  dsimp only
  rcases h17 with ⟨_, hlin, hquad⟩
  rcases h46 with ⟨hmass, hmean, hsecond⟩
  refine ⟨hlin, hquad, ?_, hmass, hmean, hsecond⟩
  field_simp [hdetraw]
  ring

end V0256Cert
