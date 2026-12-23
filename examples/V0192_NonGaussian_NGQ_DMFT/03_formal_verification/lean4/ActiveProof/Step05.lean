import DMFTFoundations

noncomputable section

namespace V0192Cert

open DMFTFoundations

theorem v0192_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka cw cp : ℕ → ℝ) :
    ((1 / (B : ℝ)) * dot B (fun b => kc b * cw b) (fun b => kc b * cw b)
      = (1 / (B : ℝ)) * sumN B (fun b => kc b ^ 2 * cw b ^ 2)) ∧
    ((1 / (B : ℝ)) * dot B (fun b => ka b * cp b) (fun b => ka b * cp b)
      = (1 / (B : ℝ)) * sumN B (fun b => ka b ^ 2 * cp b ^ 2)) ∧
    ((1 / (B : ℝ)) * dot B (fun b => kc b * cw b) (fun b => ka b * cp b)
      = (1 / (B : ℝ)) * sumN B (fun b => kc b * ka b * cw b * cp b)) := by
  constructor
  · unfold dot
    dsimp only
    exact congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
      (sumN_ext B (fun b => (kc b * cw b) * (kc b * cw b))
        (fun b => kc b ^ 2 * cw b ^ 2) (by intro b hb; ring))
  · constructor
    · unfold dot
      dsimp only
      exact congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
        (sumN_ext B (fun b => (ka b * cp b) * (ka b * cp b))
          (fun b => ka b ^ 2 * cp b ^ 2) (by intro b hb; ring))
    · unfold dot
      dsimp only
      exact congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
        (sumN_ext B (fun b => (kc b * cw b) * (ka b * cp b))
          (fun b => kc b * ka b * cw b * cp b) (by intro b hb; ring))

end V0192Cert
