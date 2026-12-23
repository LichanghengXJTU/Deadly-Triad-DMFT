import DMFTFoundations

noncomputable section

namespace V0182Cert

open DMFTFoundations

def Step05_Kstar (x : ℕ → ℝ) (b c : ℕ) : ℝ :=
  1 + x b * x c + (if b = c then 1 else 0)

def Step05_Qstar (B : ℕ) (x u v : ℕ → ℝ) : ℝ :=
  sumN B (fun b => sumN B (fun c =>
    Step05_Kstar x b c * u b * v c))

theorem v0182_ngq_step05_trace_Q_parameters
    (B : ℕ) (x aw ap : ℕ → ℝ) (kc ka : ℝ) :
    (((B : ℝ) ^ 2)⁻¹) *
        Step05_Qstar B x (fun b => kc * aw b) (fun b => kc * aw b)
      = kc ^ 2 * ((((B : ℝ) ^ 2)⁻¹) * Step05_Qstar B x aw aw) ∧
    (((B : ℝ) ^ 2)⁻¹) *
        Step05_Qstar B x (fun b => ka * ap b) (fun b => ka * ap b)
      = ka ^ 2 * ((((B : ℝ) ^ 2)⁻¹) * Step05_Qstar B x ap ap) ∧
    (((B : ℝ) ^ 2)⁻¹) *
        Step05_Qstar B x (fun b => kc * aw b) (fun b => ka * ap b)
      = (kc * ka) * ((((B : ℝ) ^ 2)⁻¹) * Step05_Qstar B x aw ap) := by
  have hww :
      Step05_Qstar B x (fun b => kc * aw b) (fun b => kc * aw b) =
        kc ^ 2 * Step05_Qstar B x aw aw := by
    unfold Step05_Qstar
    calc
      sumN B (fun b => sumN B (fun c =>
          Step05_Kstar x b c * (kc * aw b) * (kc * aw c)))
          = sumN B (fun b => sumN B (fun c =>
              kc ^ 2 * (Step05_Kstar x b c * aw b * aw c))) := by
            apply sumN_ext
            intro b hb
            apply sumN_ext
            intro c hc
            ring
      _ = sumN B (fun b => kc ^ 2 *
            sumN B (fun c => Step05_Kstar x b c * aw b * aw c)) := by
            apply sumN_ext
            intro b hb
            exact sumN_scale_l B (kc ^ 2)
              (fun c => Step05_Kstar x b c * aw b * aw c)
      _ = kc ^ 2 * sumN B (fun b => sumN B (fun c =>
            Step05_Kstar x b c * aw b * aw c)) := by
            exact sumN_scale_l B (kc ^ 2)
              (fun b => sumN B (fun c =>
                Step05_Kstar x b c * aw b * aw c))
  have hpp :
      Step05_Qstar B x (fun b => ka * ap b) (fun b => ka * ap b) =
        ka ^ 2 * Step05_Qstar B x ap ap := by
    unfold Step05_Qstar
    calc
      sumN B (fun b => sumN B (fun c =>
          Step05_Kstar x b c * (ka * ap b) * (ka * ap c)))
          = sumN B (fun b => sumN B (fun c =>
              ka ^ 2 * (Step05_Kstar x b c * ap b * ap c))) := by
            apply sumN_ext
            intro b hb
            apply sumN_ext
            intro c hc
            ring
      _ = sumN B (fun b => ka ^ 2 *
            sumN B (fun c => Step05_Kstar x b c * ap b * ap c)) := by
            apply sumN_ext
            intro b hb
            exact sumN_scale_l B (ka ^ 2)
              (fun c => Step05_Kstar x b c * ap b * ap c)
      _ = ka ^ 2 * sumN B (fun b => sumN B (fun c =>
            Step05_Kstar x b c * ap b * ap c)) := by
            exact sumN_scale_l B (ka ^ 2)
              (fun b => sumN B (fun c =>
                Step05_Kstar x b c * ap b * ap c))
  have hwp :
      Step05_Qstar B x (fun b => kc * aw b) (fun b => ka * ap b) =
        (kc * ka) * Step05_Qstar B x aw ap := by
    unfold Step05_Qstar
    calc
      sumN B (fun b => sumN B (fun c =>
          Step05_Kstar x b c * (kc * aw b) * (ka * ap c)))
          = sumN B (fun b => sumN B (fun c =>
              (kc * ka) * (Step05_Kstar x b c * aw b * ap c))) := by
            apply sumN_ext
            intro b hb
            apply sumN_ext
            intro c hc
            ring
      _ = sumN B (fun b => (kc * ka) *
            sumN B (fun c => Step05_Kstar x b c * aw b * ap c)) := by
            apply sumN_ext
            intro b hb
            exact sumN_scale_l B (kc * ka)
              (fun c => Step05_Kstar x b c * aw b * ap c)
      _ = (kc * ka) * sumN B (fun b => sumN B (fun c =>
            Step05_Kstar x b c * aw b * ap c)) := by
            exact sumN_scale_l B (kc * ka)
              (fun b => sumN B (fun c =>
                Step05_Kstar x b c * aw b * ap c))
  refine ⟨?_, ?_, ?_⟩
  · rw [hww]
    ring
  · rw [hpp]
    ring
  · rw [hwp]
    ring

end V0182Cert
