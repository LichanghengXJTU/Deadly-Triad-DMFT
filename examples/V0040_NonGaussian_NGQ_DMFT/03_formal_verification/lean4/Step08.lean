import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

def Step08_obs4 (P : Param4) (s : ℕ) : Vec :=
  fun j =>
    if j = 0 then P.p4_w s
    else if j = 1 then P.p4_pi s
    else if j = 2 then P.p4_mu s
    else P.p4_aux s

theorem v0040_ngq_step08_functional_measure_pushforward
    (Q S_cnt : ℕ) (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (P : Param4) (i k : ℕ)
    (hdet_pos : 0 < Hdd * Htt - Hdt ^ 2)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        Hdt * (yD * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
          ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
        Htt * ytau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) *
        (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k)) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * Step08_obs4 P q i)) =
      sumN Q (fun q => wq q * Step08_obs4 P q i) := by
  have hdet_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := ne_of_gt hdet_pos
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hdet_ne
  have hEnergy := h17.2.1
  have hQuad := h17.2.2
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  have h46P := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state (fun q => Step08_obs4 P q) i k hw hind
  exact And.intro hEnergy
    (And.intro hQuad
      (And.intro h46.1
        (And.intro h46.2.1
          (And.intro h46.2.2 h46P.2.1))))

end V0040Cert
