import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step08_functional_measure_pushforward
    (v1 v2 cc x1 x2 p11 p21 m1 m2 : ℝ)
    (hdet : v1 * v2 - cc ^ 2 ≠ 0) :
    (x1 * ((v2 * x1 - cc * x2) / (v1 * v2 - cc ^ 2)) +
        x2 * ((v1 * x2 - cc * x1) / (v1 * v2 - cc ^ 2))
      = (v2 * x1 ^ 2 - 2 * cc * x1 * x2 + v1 * x2 ^ 2) /
          (v1 * v2 - cc ^ 2)) ∧
    ((p11 * m1 + p21 * m2) +
        ((1 - p11) * m1 + (1 - p21) * m2) = m1 + m2) := by
  constructor
  · field_simp [hdet]
    ring
  · ring

end V0034Cert
