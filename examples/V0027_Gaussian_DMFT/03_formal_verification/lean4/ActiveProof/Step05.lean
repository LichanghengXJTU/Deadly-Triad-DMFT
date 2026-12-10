import DMFTFoundations

noncomputable section
namespace V0027Cert
open DMFTFoundations

def step05_Scompact
    (HDD HDt Htt UwD UpiD UmuD Uwt Upit UmuT Qww Qwp Qwm Qpp Qpm Qmm
      Dvar tvar Gw Gpi Gmu : ℝ) : ℝ :=
  -((1 : ℝ) / 2) *
    (Dvar * (HDD * Dvar + HDt * tvar + UwD * Gw + UpiD * Gpi + UmuD * Gmu) +
     tvar * (HDt * Dvar + Htt * tvar + Uwt * Gw + Upit * Gpi + UmuT * Gmu) +
     Gw * (UwD * Dvar + Uwt * tvar + Qww * Gw + Qwp * Gpi + Qwm * Gmu) +
     Gpi * (UpiD * Dvar + Upit * tvar + Qwp * Gw + Qpp * Gpi + Qpm * Gmu) +
     Gmu * (UmuD * Dvar + UmuT * tvar + Qwm * Gw + Qpm * Gpi + Qmm * Gmu))

def step05_Sgrouped
    (HDD HDt Htt UwD UpiD UmuD Uwt Upit UmuT Qww Qwp Qwm Qpp Qpm Qmm
      Dvar tvar Gw Gpi Gmu : ℝ) : ℝ :=
  -((1 : ℝ) / 2) *
    (Dvar ^ 2 * HDD + 2 * Dvar * tvar * HDt + tvar ^ 2 * Htt +
     2 * Dvar * Gw * UwD + 2 * Dvar * Gpi * UpiD + 2 * Dvar * Gmu * UmuD +
     2 * tvar * Gw * Uwt + 2 * tvar * Gpi * Upit + 2 * tvar * Gmu * UmuT +
     Gw ^ 2 * Qww + 2 * Gw * Gpi * Qwp + 2 * Gw * Gmu * Qwm +
     Gpi ^ 2 * Qpp + 2 * Gpi * Gmu * Qpm + Gmu ^ 2 * Qmm)

theorem v0027_step05_grouped_order_parameters
    (HDD HDt Htt UwD UpiD UmuD Uwt Upit UmuT Qww Qwp Qwm Qpp Qpm Qmm
      Dvar tvar Gw Gpi Gmu kc ka : ℝ) :
    (step05_Scompact HDD HDt Htt UwD UpiD UmuD Uwt Upit UmuT Qww Qwp Qwm Qpp Qpm Qmm Dvar tvar Gw Gpi Gmu =
      step05_Sgrouped HDD HDt Htt UwD UpiD UmuD Uwt Upit UmuT Qww Qwp Qwm Qpp Qpm Qmm Dvar tvar Gw Gpi Gmu) ∧
    ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) := by
  constructor
  · unfold step05_Scompact step05_Sgrouped
    ring
  · ring

end V0027Cert
