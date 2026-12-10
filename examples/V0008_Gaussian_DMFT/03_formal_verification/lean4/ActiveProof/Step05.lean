import DMFTFoundations

noncomputable section

namespace V0008Cert

open DMFTFoundations

theorem v0008_step05_grouped_order_parameters
    (hD hT gw gp ge K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55 : ℝ)
    (kc ka ce Gw Gpi Geta : ℝ) :
    (hD * (K11 * hD + K12 * hT + K13 * gw + K14 * gp + K15 * ge)
      + hT * (K12 * hD + K22 * hT + K23 * gw + K24 * gp + K25 * ge)
      + gw * (K13 * hD + K23 * hT + K33 * gw + K34 * gp + K35 * ge)
      + gp * (K14 * hD + K24 * hT + K34 * gw + K44 * gp + K45 * ge)
      + ge * (K15 * hD + K25 * hT + K35 * gw + K45 * gp + K55 * ge))
    =
    (hD * hD * K11 + 2 * (hD * hT) * K12 + 2 * (hD * gw) * K13
      + 2 * (hD * gp) * K14 + 2 * (hD * ge) * K15
      + hT * hT * K22 + 2 * (hT * gw) * K23 + 2 * (hT * gp) * K24
      + 2 * (hT * ge) * K25
      + gw * gw * K33 + 2 * (gw * gp) * K34 + 2 * (gw * ge) * K35
      + gp * gp * K44 + 2 * (gp * ge) * K45 + ge * ge * K55) ∧
    (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi) ∧
    ((kc * Gw) ^ 2 + 2 * ((kc * Gw) * (ka * Gpi))
      + 2 * ((kc * Gw) * (ce * Geta)) + (ka * Gpi) ^ 2
      + 2 * ((ka * Gpi) * (ce * Geta)) + (ce * Geta) ^ 2
      = kc ^ 2 * Gw ^ 2 + 2 * (kc * ka) * (Gw * Gpi)
      + 2 * (kc * ce) * (Gw * Geta) + ka ^ 2 * Gpi ^ 2
      + 2 * (ka * ce) * (Gpi * Geta) + ce ^ 2 * Geta ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end V0008Cert
