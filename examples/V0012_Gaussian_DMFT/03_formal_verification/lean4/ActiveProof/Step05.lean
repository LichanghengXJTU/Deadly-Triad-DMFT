import DMFTFoundations

noncomputable section

namespace V0012Cert

open DMFTFoundations

theorem v0012_step05_grouped_order_parameters
    (Acur Bcur hD1 hD2 ht1 ht2 gW1 gW2 gP1 gP2 : ℝ)
    (kc ka epsf Gw Gpi Gmu Geta : ℝ) :
    (- (1 / 2) * ((Acur * hD1 + Bcur * ht1 + gW1 + gP1) ^ 2
          + (Acur * hD2 + Bcur * ht2 + gW2 + gP2) ^ 2)
      =
      - ((2 : ℝ) / 2) *
        (Acur ^ 2 * ((hD1 ^ 2 + hD2 ^ 2) / 2)
          + 2 * Acur * Bcur * ((hD1 * ht1 + hD2 * ht2) / 2)
          + Bcur ^ 2 * ((ht1 ^ 2 + ht2 ^ 2) / 2)
          + 2 * Acur * ((gW1 * hD1 + gW2 * hD2) / 2)
          + 2 * Acur * ((gP1 * hD1 + gP2 * hD2) / 2)
          + 2 * Bcur * ((gW1 * ht1 + gW2 * ht2) / 2)
          + 2 * Bcur * ((gP1 * ht1 + gP2 * ht2) / 2)
          + ((gW1 ^ 2 + gW2 ^ 2) / 2)
          + ((gP1 ^ 2 + gP2 ^ 2) / 2)
          + 2 * ((gW1 * gP1 + gW2 * gP2) / 2)))
    ∧ (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)
    ∧ ((kc * Gw) * (kc * Gw) + (ka * Gpi) * (ka * Gpi)
          + (1 * Gmu) * (1 * Gmu) + (epsf * Geta) * (epsf * Geta)
          + 2 * ((kc * Gw) * (ka * Gpi))
          + 2 * ((kc * Gw) * (1 * Gmu))
          + 2 * ((kc * Gw) * (epsf * Geta))
          + 2 * ((ka * Gpi) * (1 * Gmu))
          + 2 * ((ka * Gpi) * (epsf * Geta))
          + 2 * ((1 * Gmu) * (epsf * Geta))
        =
        kc ^ 2 * Gw ^ 2 + ka ^ 2 * Gpi ^ 2 + Gmu ^ 2 + epsf ^ 2 * Geta ^ 2
          + 2 * kc * ka * Gw * Gpi
          + 2 * kc * Gw * Gmu
          + 2 * kc * epsf * Gw * Geta
          + 2 * ka * Gpi * Gmu
          + 2 * ka * epsf * Gpi * Geta
          + 2 * epsf * Gmu * Geta) := by
  constructor
  · ring
  · constructor
    · ring
    · ring

end V0012Cert
