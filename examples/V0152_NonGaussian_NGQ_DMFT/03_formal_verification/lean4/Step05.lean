import DMFTFoundations

noncomputable section

namespace V0152Cert

open DMFTFoundations

theorem v0152_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc : ℝ) (ka gw gpi : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    let QwwDirect := sumN B (fun b => sumN B (fun c => (kc * gw b) * (kc * gw c) * K b c));
    let QwwGrouped := kc ^ 2 * sumN B (fun b => sumN B (fun c => gw b * gw c * K b c));
    let QppDirect := sumN B (fun b => sumN B (fun c => (ka b * gpi b) * (ka c * gpi c) * K b c));
    let QppGrouped := sumN B (fun b => sumN B (fun c => (ka b * ka c) * (gpi b * gpi c) * K b c));
    let QwpDirect := sumN B (fun b => sumN B (fun c => (kc * gw b) * (ka c * gpi c) * K b c));
    let QwpGrouped := kc * sumN B (fun b => sumN B (fun c => ka c * gw b * gpi c * K b c));
    QwwDirect = QwwGrouped ∧ QppDirect = QppGrouped ∧ QwpDirect = QwpGrouped := by
  dsimp only
  constructor
  · have hpoint :
        sumN B (fun b => sumN B (fun c => (kc * gw b) * (kc * gw c) * K b c)) =
        sumN B (fun b => sumN B (fun c => kc ^ 2 * (gw b * gw c * K b c))) := by
      apply sumN_ext
      intro b hb
      apply sumN_ext
      intro c hc
      ring
    rw [hpoint]
    calc
      sumN B (fun b => sumN B (fun c => kc ^ 2 * (gw b * gw c * K b c)))
          = sumN B (fun b => kc ^ 2 * sumN B (fun c => gw b * gw c * K b c)) := by
            apply sumN_ext
            intro b hb
            exact sumN_scale_l B (kc ^ 2) (fun c => gw b * gw c * K b c)
      _ = kc ^ 2 * sumN B (fun b => sumN B (fun c => gw b * gw c * K b c)) := by
            exact sumN_scale_l B (kc ^ 2)
              (fun b => sumN B (fun c => gw b * gw c * K b c))
  · constructor
    · apply sumN_ext
      intro b hb
      apply sumN_ext
      intro c hc
      ring
    · have hpoint :
          sumN B (fun b => sumN B (fun c => (kc * gw b) * (ka c * gpi c) * K b c)) =
          sumN B (fun b => sumN B (fun c => kc * (ka c * gw b * gpi c * K b c))) := by
        apply sumN_ext
        intro b hb
        apply sumN_ext
        intro c hc
        ring
      rw [hpoint]
      calc
        sumN B (fun b => sumN B (fun c => kc * (ka c * gw b * gpi c * K b c)))
            = sumN B (fun b => kc * sumN B (fun c => ka c * gw b * gpi c * K b c)) := by
              apply sumN_ext
              intro b hb
              exact sumN_scale_l B kc (fun c => ka c * gw b * gpi c * K b c)
        _ = kc * sumN B (fun b => sumN B (fun c => ka c * gw b * gpi c * K b c)) := by
              exact sumN_scale_l B kc
                (fun b => sumN B (fun c => ka c * gw b * gpi c * K b c))

end V0152Cert

end
