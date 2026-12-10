import DMFTFoundations

noncomputable section

namespace V0006Cert

open DMFTFoundations

theorem v0006_step05_grouped_order_parameters
    (zD zt Gw Gp Gm HDD HDt Htt UwD Uwt UpD Upt UmD Umt
      Qww Qpp Qmm Qwp Qwm Qpm kc ka km : ℝ) :
    (zD * (HDD * zD + HDt * zt + UwD * Gw + UpD * Gp + UmD * Gm)
      + zt * (HDt * zD + Htt * zt + Uwt * Gw + Upt * Gp + Umt * Gm)
      + Gw * (UwD * zD + Uwt * zt + Qww * Gw + Qwp * Gp + Qwm * Gm)
      + Gp * (UpD * zD + Upt * zt + Qwp * Gw + Qpp * Gp + Qpm * Gm)
      + Gm * (UmD * zD + Umt * zt + Qwm * Gw + Qpm * Gp + Qmm * Gm)
    =
      HDD * zD ^ 2 + 2 * HDt * zD * zt + Htt * zt ^ 2
      + 2 * UwD * Gw * zD + 2 * Uwt * Gw * zt
      + 2 * UpD * Gp * zD + 2 * Upt * Gp * zt
      + 2 * UmD * Gm * zD + 2 * Umt * Gm * zt
      + Qww * Gw ^ 2 + Qpp * Gp ^ 2 + Qmm * Gm ^ 2
      + 2 * Qwp * Gw * Gp + 2 * Qwm * Gw * Gm + 2 * Qpm * Gp * Gm)
    ∧
    ((kc * Gw) * (ka * Gp) = (kc * ka) * (Gw * Gp)
    ∧
    (Qww * (kc * Gw) ^ 2 + 2 * Qwp * (kc * Gw) * (ka * Gp)
      + Qpp * (ka * Gp) ^ 2 + Qmm * (km * Gm) ^ 2
      + 2 * Qwm * (kc * Gw) * (km * Gm)
      + 2 * Qpm * (ka * Gp) * (km * Gm)
    =
      kc ^ 2 * Qww * Gw ^ 2 + 2 * kc * ka * Qwp * Gw * Gp
      + ka ^ 2 * Qpp * Gp ^ 2 + km ^ 2 * Qmm * Gm ^ 2
      + 2 * kc * km * Qwm * Gw * Gm
      + 2 * ka * km * Qpm * Gp * Gm)) := by
  constructor
  · ring
  · constructor
    · ring
    · ring

end V0006Cert
end
