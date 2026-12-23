import DMFTFoundations
noncomputable section
namespace V0172Cert
open DMFTFoundations

theorem v0172_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka kf : ℝ)
    (feta Ftrace geta aw api : ℕ → ℝ) :
    sumN B (fun b =>
      (kc ^ 2) * (feta b) ^ 2 * (aw b) ^ 2
      + (ka ^ 2) * (Ftrace b) ^ 2 * (api b) ^ 2
      + (kf ^ 2) * (geta b) ^ 2
      + 2 * ((kc * ka) * (feta b) * (Ftrace b) * (aw b) * (api b)
             + (kc * kf) * (feta b) * (aw b) * (geta b)
             + (ka * kf) * (Ftrace b) * (api b) * (geta b)))
    = sumN B (fun b =>
      (kc * feta b * aw b + ka * Ftrace b * api b + kf * geta b) ^ 2) := by
  apply sumN_ext
  intro b hb
  ring
end V0172Cert
end
