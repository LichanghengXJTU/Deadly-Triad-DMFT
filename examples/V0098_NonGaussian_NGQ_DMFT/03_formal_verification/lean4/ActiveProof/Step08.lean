import DMFTFoundations

noncomputable section

namespace V0098Cert

open DMFTFoundations

def Step08_det (Hdd Hdt Htt : ℝ) : ℝ := Hdd * Htt - Hdt ^ 2

def Step08_quad (Hdd Hdt Htt uD utau : ℝ) : ℝ :=
  Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2

def Step08_ratio (eps : ℝ) : ℝ := 1 / (1 - eps)

theorem v0098_ngq_step08_functional_measure_pushforward
    (Hdd Hdt Htt uD utau yD ytau eps : ℝ)
    (hHdd : 0 < Hdd)
    (hdetpos : 0 < Step08_det Hdd Hdt Htt)
    (heps : eps = 1 / 4)
    (p : Param3)
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    (uD * ((Htt * uD - Hdt * utau) / Step08_det Hdd Hdt Htt) +
        utau * ((-Hdt * uD + Hdd * utau) / Step08_det Hdd Hdt Htt) =
      Step08_quad Hdd Hdt Htt uD utau / Step08_det Hdd Hdt Htt) ∧
    (Real.exp (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / Step08_det Hdd Hdt Htt) +
        utau * ((-Hdt * uD + Hdd * utau) / Step08_det Hdd Hdt Htt))) =
      Real.exp (-(1 / (2 * Step08_det Hdd Hdt Htt)) * Step08_quad Hdd Hdt Htt uD utau)) ∧
    (Step08_ratio eps = 4 / 3 ∧ 0 < Step08_ratio eps ∧ Step08_ratio eps ≤ 4 / 3) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i) ∧
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  have hD_ne : Hdd * Htt - Hdt ^ 2 ≠ 0 := by
    have hpos : 0 < Hdd * Htt - Hdt ^ 2 := by
      simpa [Step08_det] using hdetpos
    exact ne_of_gt hpos
  have hquad_raw :
      uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
          utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2) := by
    field_simp [hD_ne]
    ring
  have hquad :
      uD * ((Htt * uD - Hdt * utau) / Step08_det Hdd Hdt Htt) +
          utau * ((-Hdt * uD + Hdd * utau) / Step08_det Hdd Hdt Htt) =
        Step08_quad Hdd Hdt Htt uD utau / Step08_det Hdd Hdt Htt := by
    simpa [Step08_det, Step08_quad] using hquad_raw
  have h17 := eq17_traj_2d_fourier_hst_completion_of_squares
    Hdd Hdt Htt uD utau yD ytau hD_ne
  dsimp only at h17
  have hexp17 := h17.2.2
  have hexp :
      Real.exp (-(1 / 2) * (uD * ((Htt * uD - Hdt * utau) / Step08_det Hdd Hdt Htt) +
          utau * ((-Hdt * uD + Hdd * utau) / Step08_det Hdd Hdt Htt))) =
        Real.exp (-(1 / (2 * Step08_det Hdd Hdt Htt)) *
          Step08_quad Hdd Hdt Htt uD utau) := by
    have h := congrArg Real.exp hexp17
    simpa [Step08_det, Step08_quad] using h
  have hratio_eq : Step08_ratio eps = 4 / 3 := by
    rw [Step08_ratio, heps]
    norm_num
  have hratio_pos : 0 < Step08_ratio eps := by
    rw [hratio_eq]
    norm_num
  have hratio_le : Step08_ratio eps ≤ 4 / 3 := le_of_eq hratio_eq
  have hratio : Step08_ratio eps = 4 / 3 ∧ 0 < Step08_ratio eps ∧ Step08_ratio eps ≤ 4 / 3 :=
    And.intro hratio_eq (And.intro hratio_pos hratio_le)
  have hpush := eq46_functional_particle_pushforward_conservation
    Q S_cnt wq ind_state z_next i k hw hind
  exact And.intro hquad (And.intro hexp (And.intro hratio hpush))

end V0098Cert
