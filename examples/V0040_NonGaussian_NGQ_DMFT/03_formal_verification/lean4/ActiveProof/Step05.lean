import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step05_trace_Q_parameters (H1 H2 U1 U2 : ℝ) :
    (((H1 ^ 2 + H2 ^ 2) / 2) * ((U1 ^ 2 + U2 ^ 2) / 2) -
        ((H1 * U1 + H2 * U2) / 2) ^ 2) =
      (H1 * U2 - H2 * U1) ^ 2 / 4 := by
  ring

end V0040Cert
