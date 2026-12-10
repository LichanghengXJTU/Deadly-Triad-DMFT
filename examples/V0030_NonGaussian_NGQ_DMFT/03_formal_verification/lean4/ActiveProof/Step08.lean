import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step08_functional_measure_pushforward
    (q11 q12 q22 l1 l2 w1 w2 K11 K13 K21 K23 K31 K33 : ℝ)
    (hdet : q11 * q22 - q12 ^ 2 ≠ 0) :
    ((q22 * l1 ^ 2 - 2 * q12 * l1 * l2 + q11 * l2 ^ 2) /
        (q11 * q22 - q12 ^ 2)
      = l1 * ((q22 * l1 - q12 * l2) / (q11 * q22 - q12 ^ 2)) +
        l2 * ((-q12 * l1 + q11 * l2) / (q11 * q22 - q12 ^ 2))) ∧
    ((w1 * K11 + w2 * K21 + (1 - w1 - w2) * K31) +
        (w1 * (1 - K11 - K13) + w2 * (1 - K21 - K23) +
          (1 - w1 - w2) * (1 - K31 - K33)) +
        (w1 * K13 + w2 * K23 + (1 - w1 - w2) * K33)
      = w1 + w2 + (1 - w1 - w2)) := by
  constructor
  · have hq : q11 * q22 - q12 ^ 2 ≠ 0 := hdet
    field_simp [hq]
    ring
  · ring

end V0030Cert
