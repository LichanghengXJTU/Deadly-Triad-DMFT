import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step04_trace_36_term_expansion
    (Ftr1 Ftr2 Ftr3 Ftr4 Ftr5 Ftr6 Jc1 Jc2 Jc3 Jc4 Jc5 Jc6 : ℝ) :
    (Ftr1 * Jc1 + Ftr2 * Jc2 + Ftr3 * Jc3 + Ftr4 * Jc4 + Ftr5 * Jc5 + Ftr6 * Jc6) ^ 2 =
      Ftr1 * Ftr1 * Jc1 * Jc1 + Ftr1 * Ftr2 * Jc1 * Jc2 +
      Ftr1 * Ftr3 * Jc1 * Jc3 + Ftr1 * Ftr4 * Jc1 * Jc4 +
      Ftr1 * Ftr5 * Jc1 * Jc5 + Ftr1 * Ftr6 * Jc1 * Jc6 +
      Ftr2 * Ftr1 * Jc2 * Jc1 + Ftr2 * Ftr2 * Jc2 * Jc2 +
      Ftr2 * Ftr3 * Jc2 * Jc3 + Ftr2 * Ftr4 * Jc2 * Jc4 +
      Ftr2 * Ftr5 * Jc2 * Jc5 + Ftr2 * Ftr6 * Jc2 * Jc6 +
      Ftr3 * Ftr1 * Jc3 * Jc1 + Ftr3 * Ftr2 * Jc3 * Jc2 +
      Ftr3 * Ftr3 * Jc3 * Jc3 + Ftr3 * Ftr4 * Jc3 * Jc4 +
      Ftr3 * Ftr5 * Jc3 * Jc5 + Ftr3 * Ftr6 * Jc3 * Jc6 +
      Ftr4 * Ftr1 * Jc4 * Jc1 + Ftr4 * Ftr2 * Jc4 * Jc2 +
      Ftr4 * Ftr3 * Jc4 * Jc3 + Ftr4 * Ftr4 * Jc4 * Jc4 +
      Ftr4 * Ftr5 * Jc4 * Jc5 + Ftr4 * Ftr6 * Jc4 * Jc6 +
      Ftr5 * Ftr1 * Jc5 * Jc1 + Ftr5 * Ftr2 * Jc5 * Jc2 +
      Ftr5 * Ftr3 * Jc5 * Jc3 + Ftr5 * Ftr4 * Jc5 * Jc4 +
      Ftr5 * Ftr5 * Jc5 * Jc5 + Ftr5 * Ftr6 * Jc5 * Jc6 +
      Ftr6 * Ftr1 * Jc6 * Jc1 + Ftr6 * Ftr2 * Jc6 * Jc2 +
      Ftr6 * Ftr3 * Jc6 * Jc3 + Ftr6 * Ftr4 * Jc6 * Jc4 +
      Ftr6 * Ftr5 * Jc6 * Jc5 + Ftr6 * Ftr6 * Jc6 * Jc6 := by
  ring

end V0020Cert
