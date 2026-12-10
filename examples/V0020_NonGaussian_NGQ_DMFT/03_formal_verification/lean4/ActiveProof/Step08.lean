import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step08_functional_measure_pushforward
    (a b c xi1 xi2 p q r u v s t : ℝ)
    (hΔ : a * c - b ^ 2 ≠ 0) :
    ((1 / (a * c - b ^ 2)) * (c * xi1 ^ 2 - b * xi1 * xi2)
        + (1 / (a * c - b ^ 2)) * (-b * xi2 * xi1 + a * xi2 ^ 2)
        = (c * xi1 ^ 2 - 2 * b * xi1 * xi2 + a * xi2 ^ 2) /
            (a * c - b ^ 2)) ∧
    (p * (q + r + (1 - q - r)) * (s + (1 - s))
        + (1 - p) * (u + v + (1 - u - v)) * (t + (1 - t)) = 1) := by
  constructor
  · field_simp [hΔ]
    ring
  · have hq : q + r + (1 - q - r) = 1 := by ring
    have hs : s + (1 - s) = 1 := by ring
    have hu : u + v + (1 - u - v) = 1 := by ring
    have ht : t + (1 - t) = 1 := by ring
    calc
      p * (q + r + (1 - q - r)) * (s + (1 - s))
          + (1 - p) * (u + v + (1 - u - v)) * (t + (1 - t))
          = p * 1 * 1 + (1 - p) * 1 * 1 := by
            rw [hq, hs, hu, ht]
      _ = 1 := by ring

end V0020Cert
