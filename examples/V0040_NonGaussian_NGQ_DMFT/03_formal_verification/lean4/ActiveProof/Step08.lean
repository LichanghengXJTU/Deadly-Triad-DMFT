import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step08_functional_measure_pushforward
    (Gww Gweta Getaw Getaeta q1 q2 : ℝ)
    (hdet : Gww * Getaeta - Gweta * Getaw ≠ 0)
    (w1 w2 w3 T11 T12 T21 T22 T31 T32 : ℝ) :
    ((Gww * Getaeta - Gweta * Getaw) *
        ((Getaeta * q1 ^ 2 - Gweta * q1 * q2 - Getaw * q1 * q2 + Gww * q2 ^ 2) /
          (Gww * Getaeta - Gweta * Getaw)) =
      Getaeta * q1 ^ 2 + Gww * q2 ^ 2 - Gweta * q1 * q2 - Getaw * q1 * q2) ∧
    (w1 * T11 + w1 * T12 + w1 * (1 - T11 - T12) +
        w2 * T21 + w2 * T22 + w2 * (1 - T21 - T22) +
        w3 * T31 + w3 * T32 + w3 * (1 - T31 - T32) =
      w1 + w2 + w3) := by
  constructor
  · field_simp [hdet]
    ring
  · ring

end V0040Cert
