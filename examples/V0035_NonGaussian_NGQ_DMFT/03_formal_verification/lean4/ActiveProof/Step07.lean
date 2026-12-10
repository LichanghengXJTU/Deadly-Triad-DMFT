import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

theorem v0035_ngq_step07_kernel_span_projection
    (B N F w1 w2 phi1 phi2 phi3 phi4 : ℝ) :
    (F * (phi1 * w1 + phi2 * w2) / (B * Real.sqrt N) =
        (phi1 / (B * Real.sqrt N)) * (F * w1) +
          (phi2 / (B * Real.sqrt N)) * (F * w2)) ∧
      (F * (phi3 * w1 + phi4 * w2) / (B * Real.sqrt N) =
        (phi3 / (B * Real.sqrt N)) * (F * w1) +
          (phi4 / (B * Real.sqrt N)) * (F * w2)) := by
  constructor
  · simp only [div_eq_mul_inv]
    ring
  · simp only [div_eq_mul_inv]
    ring

end V0035Cert
