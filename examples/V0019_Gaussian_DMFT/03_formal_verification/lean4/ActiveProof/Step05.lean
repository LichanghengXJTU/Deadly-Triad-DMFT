import DMFTFoundations

noncomputable section

namespace V0019Cert

open DMFTFoundations

/-- V0019 (GAUSSIAN_10_STEP), Step 5: multi-sector collective DMFT order
parameters `H`, `U`, `Q` and the quadratic-multiplier scaling.

* The first conjunct is the grouping of the expanded Gaussian action into the
  kinetic (`H`) block and the multiplier (`U`, `Q`) blocks
  (`Scompact = Sgrouped` of the certified Wolfram check).
* The second conjunct is the multiplicative scaling of the off-diagonal
  quadratic multiplier with the unit bridge `k_c = 1` and the exact bridge
  `k_a = f*(s)`.
* The third conjunct reassembles the quadratic-multiplier noise into the
  grouped `Q`-block form (`NoiseRaw = NoiseGrouped`), with the scaled blocks
  `Q_ww = k_c^2 Q^0_ww`, `Q_wpi = k_c k_a Q^0_wpi`, `Q_wm = k_c k_m Q^0_wm`,
  `Q_pipi = k_a^2 Q^0_pipi`, `Q_pim = k_a k_m Q^0_pim`, `Q_mm = k_m^2 Q^0_mm`.

(No `learned` sector is active in this configuration, so no 4-sector
`learned` second-moment block is required.) -/
theorem v0019_step05_grouped_order_parameters
    (hD1 hD2 ht1 ht2 fwD fwt fpD fpt : ℝ)
    (kc ka km Gw Gpi Gmu : ℝ) :
    ( ((2 * fwD ^ 2 + fwt ^ 2 + fpD ^ 2) * (hD1 ^ 2 + hD2 ^ 2)
        + 2 * (fwD * fpD + fwt * fpt + fwD * fwt + fpD * fpt)
            * (hD1 * ht1 + hD2 * ht2)
        + (fpD ^ 2 + 2 * fpt ^ 2 + fwt ^ 2) * (ht1 ^ 2 + ht2 ^ 2)) =
      ( (hD1 ^ 2 + hD2 ^ 2) * (fwD ^ 2 + fwt ^ 2)
        + 2 * (hD1 * ht1 + hD2 * ht2) * (fwD * fpD + fwt * fpt)
        + (ht1 ^ 2 + ht2 ^ 2) * (fpD ^ 2 + fpt ^ 2)
        + (hD1 ^ 2 + hD2 ^ 2) * (fwD ^ 2 + fpD ^ 2)
        + 2 * (hD1 * ht1 + hD2 * ht2) * (fwD * fwt + fpD * fpt)
        + (ht1 ^ 2 + ht2 ^ 2) * (fwt ^ 2 + fpt ^ 2)) ) ∧
    ( (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi) ) ∧
    ( kc ^ 2 * Gw ^ 2 + 2 * ((kc * ka) * (Gw * Gpi))
        + 2 * ((kc * km) * (Gw * Gmu))
        + ka ^ 2 * Gpi ^ 2 + 2 * ((ka * km) * (Gpi * Gmu))
        + km ^ 2 * Gmu ^ 2 =
      (kc * Gw) ^ 2 + 2 * ((kc * Gw) * (ka * Gpi))
        + 2 * ((kc * Gw) * (km * Gmu))
        + (ka * Gpi) ^ 2 + 2 * ((ka * Gpi) * (km * Gmu))
        + (km * Gmu) ^ 2 ) := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end V0019Cert

end
