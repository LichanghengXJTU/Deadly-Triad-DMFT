import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step05_trace_Q_parameters
    (kc ka Qwwbase Qwpbase Qppbase : ℝ) :
    (kc ^ 2 * Qwwbase) * (ka ^ 2 * Qppbase) -
      (kc * ka * Qwpbase) * (kc * ka * Qwpbase)
    = kc ^ 2 * ka ^ 2 * (Qwwbase * Qppbase - Qwpbase * Qwpbase) := by
  ring

end V0030Cert
