import DMFTFoundations

noncomputable section

namespace V0256Cert

open DMFTFoundations

theorem v0256_ngq_step05_trace_Q_parameters
    (B : ℕ) (hB : 0 < B)
    (K : ℕ → ℕ → ℝ) (F k0 dw dpi : ℕ → ℝ)
    (eta_w eta_pi : ℝ) :
    ((eta_w ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => sumN B (fun c =>
          K b c * F b * F c * dw b * dw c)) =
     (eta_w ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => sumN B (fun c =>
          K b c * (F b * dw b) * (F c * dw c)))) ∧
    ((eta_pi ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => sumN B (fun c =>
          K b c * k0 b * k0 c * dpi b * dpi c)) =
     (eta_pi ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => sumN B (fun c =>
          K b c * (k0 b * dpi b) * (k0 c * dpi c)))) ∧
    ((eta_w * eta_pi / (2 * ((B : ℝ) ^ 2))) *
        sumN B (fun b => sumN B (fun c =>
          K b c * (F b * k0 c * dw b * dpi c + k0 b * F c * dpi b * dw c))) =
     (eta_w * eta_pi / (2 * ((B : ℝ) ^ 2))) *
        sumN B (fun b => sumN B (fun c =>
          K b c * ((F b * dw b) * (k0 c * dpi c) +
                   (k0 b * dpi b) * (F c * dw c))))) := by
  constructor
  · have hww :
        sumN B (fun b => sumN B (fun c =>
          K b c * F b * F c * dw b * dw c)) =
        sumN B (fun b => sumN B (fun c =>
          K b c * (F b * dw b) * (F c * dw c))) := by
      apply sumN_ext
      intro b hb
      apply sumN_ext
      intro c hc
      ring
    exact congrArg (fun x : ℝ => (eta_w ^ 2 / ((B : ℝ) ^ 2)) * x) hww
  · constructor
    · have hpp :
          sumN B (fun b => sumN B (fun c =>
            K b c * k0 b * k0 c * dpi b * dpi c)) =
          sumN B (fun b => sumN B (fun c =>
            K b c * (k0 b * dpi b) * (k0 c * dpi c))) := by
        apply sumN_ext
        intro b hb
        apply sumN_ext
        intro c hc
        ring
      exact congrArg (fun x : ℝ => (eta_pi ^ 2 / ((B : ℝ) ^ 2)) * x) hpp
    · have hwp :
          sumN B (fun b => sumN B (fun c =>
            K b c * (F b * k0 c * dw b * dpi c +
                     k0 b * F c * dpi b * dw c))) =
          sumN B (fun b => sumN B (fun c =>
            K b c * ((F b * dw b) * (k0 c * dpi c) +
                     (k0 b * dpi b) * (F c * dw c)))) := by
        apply sumN_ext
        intro b hb
        apply sumN_ext
        intro c hc
        ring
      exact congrArg
        (fun x : ℝ => (eta_w * eta_pi / (2 * ((B : ℝ) ^ 2))) * x) hwp

end V0256Cert

end
