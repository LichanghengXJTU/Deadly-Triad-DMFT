import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step08_functional_measure_pushforward
    (Q S : ℕ)
    (wq : Vec)
    (ind_state : ℕ → ℕ → ℝ)
    (z_next : ℕ → Vec)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1)
    (i k : ℕ)
    (p3 : Param3) :
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  constructor
  · have h17 := eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau 0 0 hdet
    dsimp only at h17
    have he : -(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
      -(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) := by
      simpa using h17.2.2
    have hnegcancel (x : ℝ) : (-2 : ℝ) * (-(1 / 2) * x) = x := by
      ring_nf
    calc
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
          (-2 : ℝ) * (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
              utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))) := by
        exact (hnegcancel _).symm
      _ = (-2 : ℝ) * (-(1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) := by
        exact congrArg (fun x => (-2 : ℝ) * x) he
      _ = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
        field_simp [hdet]
        ring
  · have h46 := eq46_functional_particle_pushforward_conservation
        Q S wq ind_state z_next i k hw hind
    exact ⟨h46.1, h46.2.1, h46.2.2⟩

end V0025Cert
