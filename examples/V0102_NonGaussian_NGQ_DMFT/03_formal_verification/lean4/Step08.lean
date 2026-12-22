import DMFTFoundations

noncomputable section

namespace V0102Cert

open DMFTFoundations

def Step08_coord4 (N : ℕ) (p : Param4) : Vec :=
  fun j => if j < N then p.p4_w j + p.p4_pi j + p.p4_mu j + p.p4_aux j else 0

def Step08_shift (N : ℕ) (p : Param4) (z : ℕ → Vec) : ℕ → Vec :=
  fun q j => z q j + Step08_coord4 N p j

theorem v0102_ngq_step08_functional_measure_pushforward
    (Q S N : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z : ℕ → Vec)
    (p4 : Param4) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1) :
    ((Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) =
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
       utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
    ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1
     ∧
     sumN S (fun s => sumN Q (fun q =>
         wq q * ind_state q s * Step08_shift N p4 z q i))
       = sumN Q (fun q => wq q * Step08_shift N p4 z q i)
     ∧
     sumN S (fun s => sumN Q (fun q =>
         wq q * ind_state q s *
           (Step08_shift N p4 z q i * Step08_shift N p4 z q k)))
       = sumN Q (fun q =>
           wq q * (Step08_shift N p4 z q i * Step08_shift N p4 z q k))) := by
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau 1 0 hdet
  dsimp only at h17
  have hq := h17.2.2
  have hq' :
      -(1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
           utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) =
        -(1 / 2) *
          ((Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
            (Hdd * Htt - Hdt ^ 2)) := by
    rw [hq]
    field_simp [hdet] <;> ring
  have hquad :
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) =
        (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
         utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))) := by
    linarith [hq']
  have h46 := eq46_functional_particle_pushforward_conservation
    Q S wq ind_state (Step08_shift N p4 z) i k hw hind
  exact ⟨hquad, h46⟩

end V0102Cert

end
