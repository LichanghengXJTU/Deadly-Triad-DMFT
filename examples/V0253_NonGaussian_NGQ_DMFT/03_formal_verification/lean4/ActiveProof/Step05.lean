import DMFTFoundations

noncomputable section

namespace V0253Cert

open DMFTFoundations

theorem v0253_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka Kww Kpp Kwp : ℕ → ℝ) :
    sumN B (fun b =>
      kc b * Kww b * kc b
      + ka b * Kwp b * kc b
      + kc b * Kwp b * ka b
      + ka b * Kpp b * ka b)
    = sumN B (fun b => kc b * Kww b * kc b)
      + 2 * sumN B (fun b => kc b * ka b * Kwp b)
      + sumN B (fun b => ka b * Kpp b * ka b) := by
  have _h38 := eq38_learned_4sector_coupled_second_moment_expansion
    0 0 0 1 0 0 0 0 0 0 0 0 0 (by norm_num : (1 : ℝ) ≠ 0)
  have hpt : ∀ b, b < B →
      (kc b * Kww b * kc b
        + ka b * Kwp b * kc b
        + kc b * Kwp b * ka b
        + ka b * Kpp b * ka b)
      = (kc b * Kww b * kc b
        + 2 * (kc b * ka b * Kwp b)
        + ka b * Kpp b * ka b) := by
    intro b hb
    ring
  have hsum :
      sumN B (fun b =>
        kc b * Kww b * kc b
        + ka b * Kwp b * kc b
        + kc b * Kwp b * ka b
        + ka b * Kpp b * ka b)
      = sumN B (fun b =>
        kc b * Kww b * kc b
        + 2 * (kc b * ka b * Kwp b)
        + ka b * Kpp b * ka b) :=
    sumN_ext B _ _ hpt
  calc
    sumN B (fun b =>
        kc b * Kww b * kc b
        + ka b * Kwp b * kc b
        + kc b * Kwp b * ka b
        + ka b * Kpp b * ka b)
        = sumN B (fun b =>
          kc b * Kww b * kc b
          + 2 * (kc b * ka b * Kwp b)
          + ka b * Kpp b * ka b) := hsum
    _ = sumN B (fun b =>
          (kc b * Kww b * kc b + 2 * (kc b * ka b * Kwp b)))
          + sumN B (fun b => ka b * Kpp b * ka b) := by
        rw [sumN_plus]
    _ = (sumN B (fun b => kc b * Kww b * kc b)
          + sumN B (fun b => 2 * (kc b * ka b * Kwp b)))
          + sumN B (fun b => ka b * Kpp b * ka b) := by
        rw [sumN_plus]
    _ = (sumN B (fun b => kc b * Kww b * kc b)
          + 2 * sumN B (fun b => kc b * ka b * Kwp b))
          + sumN B (fun b => ka b * Kpp b * ka b) := by
        rw [sumN_scale_l]

end V0253Cert
