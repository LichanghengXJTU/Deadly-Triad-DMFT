import DMFTFoundations

noncomputable section

namespace V0248Cert
open DMFTFoundations

theorem v0248_ngq_step05_trace_Q_parameters
    (B : ℕ) (delta : ℕ → ℕ → ℝ) (kc ka : ℝ) (aw ap : ℕ → ℝ) :
    let Qww : ℝ := sumN B (fun b => sumN B (fun c => delta b c * (kc * aw b) * (kc * aw c)))
    let Qpp : ℝ := sumN B (fun b => sumN B (fun c => delta b c * (ka * ap b) * (ka * ap c)))
    let Qwp : ℝ := sumN B (fun b => sumN B (fun c => delta b c * (kc * aw b) * (ka * ap c)))
    let Fww : ℝ := sumN B (fun b => sumN B (fun c => delta b c * aw b * aw c))
    let Fpp : ℝ := sumN B (fun b => sumN B (fun c => delta b c * ap b * ap c))
    let Fwp : ℝ := sumN B (fun b => sumN B (fun c => delta b c * aw b * ap c))
    Qww = kc ^ 2 * Fww ∧ Qpp = ka ^ 2 * Fpp ∧ Qwp = (kc * ka) * Fwp := by
  dsimp only
  constructor
  · have hinner :
        ∀ b, sumN B (fun c => delta b c * (kc * aw b) * (kc * aw c)) =
          kc ^ 2 * sumN B (fun c => delta b c * aw b * aw c) := by
      intro b
      calc
        sumN B (fun c => delta b c * (kc * aw b) * (kc * aw c))
            = sumN B (fun c => kc ^ 2 * (delta b c * aw b * aw c)) := by
                apply sumN_ext
                intro c hc
                ring
        _ = kc ^ 2 * sumN B (fun c => delta b c * aw b * aw c) := by
                exact sumN_scale_l B (kc ^ 2) (fun c => delta b c * aw b * aw c)
    calc
      sumN B (fun b => sumN B (fun c => delta b c * (kc * aw b) * (kc * aw c)))
          = sumN B (fun b => kc ^ 2 * sumN B (fun c => delta b c * aw b * aw c)) := by
              apply sumN_ext
              intro b hb
              exact hinner b
      _ = kc ^ 2 * sumN B (fun b => sumN B (fun c => delta b c * aw b * aw c)) := by
              exact sumN_scale_l B (kc ^ 2)
                (fun b => sumN B (fun c => delta b c * aw b * aw c))
  · constructor
    · have hinner :
          ∀ b, sumN B (fun c => delta b c * (ka * ap b) * (ka * ap c)) =
            ka ^ 2 * sumN B (fun c => delta b c * ap b * ap c) := by
        intro b
        calc
          sumN B (fun c => delta b c * (ka * ap b) * (ka * ap c))
              = sumN B (fun c => ka ^ 2 * (delta b c * ap b * ap c)) := by
                  apply sumN_ext
                  intro c hc
                  ring
          _ = ka ^ 2 * sumN B (fun c => delta b c * ap b * ap c) := by
                  exact sumN_scale_l B (ka ^ 2) (fun c => delta b c * ap b * ap c)
      calc
        sumN B (fun b => sumN B (fun c => delta b c * (ka * ap b) * (ka * ap c)))
            = sumN B (fun b => ka ^ 2 * sumN B (fun c => delta b c * ap b * ap c)) := by
                apply sumN_ext
                intro b hb
                exact hinner b
        _ = ka ^ 2 * sumN B (fun b => sumN B (fun c => delta b c * ap b * ap c)) := by
                exact sumN_scale_l B (ka ^ 2)
                  (fun b => sumN B (fun c => delta b c * ap b * ap c))
    · have hinner :
          ∀ b, sumN B (fun c => delta b c * (kc * aw b) * (ka * ap c)) =
            (kc * ka) * sumN B (fun c => delta b c * aw b * ap c) := by
        intro b
        calc
          sumN B (fun c => delta b c * (kc * aw b) * (ka * ap c))
              = sumN B (fun c => (kc * ka) * (delta b c * aw b * ap c)) := by
                  apply sumN_ext
                  intro c hc
                  ring
          _ = (kc * ka) * sumN B (fun c => delta b c * aw b * ap c) := by
                  exact sumN_scale_l B (kc * ka) (fun c => delta b c * aw b * ap c)
      calc
        sumN B (fun b => sumN B (fun c => delta b c * (kc * aw b) * (ka * ap c)))
            = sumN B (fun b => (kc * ka) * sumN B (fun c => delta b c * aw b * ap c)) := by
                apply sumN_ext
                intro b hb
                exact hinner b
        _ = (kc * ka) * sumN B (fun b => sumN B (fun c => delta b c * aw b * ap c)) := by
                exact sumN_scale_l B (kc * ka)
                  (fun b => sumN B (fun c => delta b c * aw b * ap c))

end V0248Cert

end
