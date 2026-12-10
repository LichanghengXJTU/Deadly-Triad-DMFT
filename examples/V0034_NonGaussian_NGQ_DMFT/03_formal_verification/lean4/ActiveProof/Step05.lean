import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step05_trace_Q_parameters
    (kc ka sw1 sw2 sa1 sa2 : ℝ) :
    (kc * sw1 + ka * sa1) ^ 2 + (kc * sw2 + ka * sa2) ^ 2 =
      kc ^ 2 * (sw1 ^ 2 + sw2 ^ 2) +
        2 * (kc * ka * (sw1 * sa1 + sw2 * sa2)) +
          ka ^ 2 * (sa1 ^ 2 + sa2 ^ 2) := by
  ring

end V0034Cert
