import DMFTFoundations

noncomputable section

namespace V0003Cert

open DMFTFoundations

theorem v0003_step05_grouped_order_parameters
    (cw cpia pw pp hd ht kc ka gw gpi : ℝ) :
    (-(1 / 2) * (cw * pw + hd + ht) ^ 2
      - (1 / 2) * (cpia * pp + 2 * hd - ht) ^ 2
      - cw * cpia * pw * pp
      = -(1 / 2) * (cw ^ 2 * pw ^ 2 + cpia ^ 2 * pp ^ 2
          + 2 * cw * cpia * pw * pp
          + 5 * hd ^ 2 - 2 * hd * ht + 2 * ht ^ 2
          + 2 * cw * (pw * hd + pw * ht)
          + 2 * cpia * (2 * pp * hd - pp * ht))) ∧
    ((kc * gw) * (ka * gpi) = (kc * ka) * (gw * gpi)) ∧
    (-(1 / 2) * (kc * gw + ka * gpi) ^ 2
      = -(1 / 2) * (kc ^ 2 * gw ^ 2 + 2 * kc * ka * (gw * gpi) + ka ^ 2 * gpi ^ 2)) := by
  constructor
  · ring
  · constructor
    · ring
    · ring

end V0003Cert
