import DMFTFoundations

noncomputable section

namespace V0116Cert

open DMFTFoundations

theorem v0116_ngq_step05_trace_Q_parameters
    (B : ℕ) (sigpi2 : ℝ) (hsp : sigpi2 ≠ 0)
    (kc ka rho delta Ract : Vec) :
    ((1 / (B : ℝ)) *
        sumN B (fun b => (kc b * rho b * delta b) ^ 2)
      = (1 / (B : ℝ)) *
        sumN B (fun b => kc b ^ 2 * rho b ^ 2 * delta b ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b => (ka b * rho b * delta b * Ract b / sigpi2) ^ 2)
      = (1 / (B : ℝ)) *
        sumN B (fun b => ka b ^ 2 * rho b ^ 2 * delta b ^ 2 * Ract b ^ 2 / sigpi2 ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (kc b * rho b * delta b) * (ka b * rho b * delta b * Ract b / sigpi2))
      = (1 / (B : ℝ)) *
        sumN B (fun b => kc b * ka b * rho b ^ 2 * delta b ^ 2 * Ract b / sigpi2)) := by
  have hww :
      sumN B (fun b => (kc b * rho b * delta b) ^ 2)
        = sumN B (fun b => kc b ^ 2 * rho b ^ 2 * delta b ^ 2) := by
    apply sumN_ext
    intro b hb
    ring
  have hppi :
      sumN B (fun b => (ka b * rho b * delta b * Ract b / sigpi2) ^ 2)
        = sumN B (fun b => ka b ^ 2 * rho b ^ 2 * delta b ^ 2 * Ract b ^ 2 / sigpi2 ^ 2) := by
    apply sumN_ext
    intro b hb
    field_simp [hsp]
    ring
  have hwp :
      sumN B (fun b =>
          (kc b * rho b * delta b) * (ka b * rho b * delta b * Ract b / sigpi2))
        = sumN B (fun b => kc b * ka b * rho b ^ 2 * delta b ^ 2 * Ract b / sigpi2) := by
    apply sumN_ext
    intro b hb
    field_simp [hsp]
    ring
  constructor
  · rw [hww]
  · constructor
    · rw [hppi]
    · rw [hwp]

end V0116Cert
