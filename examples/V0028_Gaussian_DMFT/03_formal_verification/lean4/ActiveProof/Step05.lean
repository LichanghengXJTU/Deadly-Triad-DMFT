import DMFTFoundations

noncomputable section

namespace V0028Cert

open DMFTFoundations

theorem v0028_step05_grouped_order_parameters
    (kc ka Gw Gpi Gmu hD hT bW bP bM : ℝ)
    (HDD HDt Htt UwD UwT UpD UpT UmD UmT : ℝ)
    (Qww Qwp Qpp Qwm Qpm Qmm : ℝ) :
    ( ( (HDD * hD + HDt * hT + UwD * bW + UpD * bP + UmD * bM) * hD
        + (HDt * hD + Htt * hT + UwT * bW + UpT * bP + UmT * bM) * hT
        + (UwD * hD + UwT * hT + Qww * bW + Qwp * bP + Qwm * bM) * bW
        + (UpD * hD + UpT * hT + Qwp * bW + Qpp * bP + Qpm * bM) * bP
        + (UmD * hD + UmT * hT + Qwm * bW + Qpm * bP + Qmm * bM) * bM )
      = ( HDD * hD ^ 2 + 2 * HDt * hD * hT + Htt * hT ^ 2
        + 2 * UwD * hD * bW + 2 * UwT * hT * bW
        + 2 * UpD * hD * bP + 2 * UpT * hT * bP
        + 2 * UmD * hD * bM + 2 * UmT * hT * bM
        + Qww * bW ^ 2 + 2 * Qwp * bW * bP + Qpp * bP ^ 2
        + 2 * Qwm * bW * bM + 2 * Qpm * bP * bM + Qmm * bM ^ 2 ) )
    ∧
    ( (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi) )
    ∧
    ( (kc * Gw) ^ 2 + 2 * (kc * Gw) * (ka * Gpi) + (ka * Gpi) ^ 2 + Gmu ^ 2
      + 2 * (kc * Gw) * Gmu + 2 * (ka * Gpi) * Gmu
      = kc ^ 2 * Gw ^ 2 + 2 * (kc * ka) * (Gw * Gpi) + ka ^ 2 * Gpi ^ 2
        + Gmu ^ 2 + 2 * (kc * Gw) * Gmu + 2 * (ka * Gpi) * Gmu ) := by
  constructor
  · ring
  · constructor
    · ring
    · ring

end V0028Cert
