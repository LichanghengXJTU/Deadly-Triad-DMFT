import DMFTFoundations

noncomputable section

namespace V0162Cert

open DMFTFoundations

theorem v0162_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (p : Param3)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (i : ℕ) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * uD * aD + Hdt * (uD * atau + utau * aD) + Htt * utau * atau =
      uD * uD + utau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q i))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q i)) := by
  dsimp only
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau uD utau hdet
  dsimp only at h17
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i i hw hind
  rcases h17 with ⟨_, hlin, hquad⟩
  rcases h46 with ⟨hmass, hfirst, hsecond⟩
  exact ⟨hlin, hquad, hmass, hfirst, hsecond⟩

end V0162Cert
