import DMFTFoundations

noncomputable section

namespace V0026Cert

open DMFTFoundations

theorem v0026_step05_grouped_order_parameters
    (kc ka epsf Gw Gpi Geta Fmu : ℝ)
    (hw hp hm he xw xp xe rW rT rE : ℝ) :
    let Fw : ℝ := kc * Gw
    let Fpi : ℝ := ka * Gpi
    let Feta : ℝ := epsf * Geta
    (Fw * Fpi = (kc * ka) * (Gw * Gpi)) ∧
    (Fw * Fw = kc ^ 2 * Gw ^ 2) ∧
    (Fpi * Fpi = ka ^ 2 * Gpi ^ 2) ∧
    (Feta * Feta = epsf ^ 2 * Geta ^ 2) ∧
    (Fw * Feta = (kc * epsf) * (Gw * Geta)) ∧
    (Fpi * Feta = (ka * epsf) * (Gpi * Geta)) ∧
    (-(1 / 2) * (Fw * hw + Fpi * hp + Fmu * hm + Feta * he
          - xw * rW - xp * rT - xe * rE) ^ 2
      =
      -(1 / 2) * ((Fw * Fw) * hw ^ 2 + (Fpi * Fpi) * hp ^ 2
          + (Fmu * Fmu) * hm ^ 2 + (Feta * Feta) * he ^ 2
          + 2 * (Fw * Fpi) * hw * hp + 2 * (Fw * Fmu) * hw * hm
          + 2 * (Fw * Feta) * hw * he + 2 * (Fpi * Fmu) * hp * hm
          + 2 * (Fpi * Feta) * hp * he + 2 * (Fmu * Feta) * hm * he)
      + ((Fw * rW) * hw * xw + (Fw * rT) * hw * xp + (Fw * rE) * hw * xe
          + (Fpi * rW) * hp * xw + (Fpi * rT) * hp * xp + (Fpi * rE) * hp * xe
          + (Fmu * rW) * hm * xw + (Fmu * rT) * hm * xp + (Fmu * rE) * hm * xe
          + (Feta * rW) * he * xw + (Feta * rT) * he * xp + (Feta * rE) * he * xe)
      - (1 / 2) * ((rW * rW) * xw ^ 2 + (rT * rT) * xp ^ 2
          + (rE * rE) * xe ^ 2 + 2 * (rW * rT) * xw * xp
          + 2 * (rW * rE) * xw * xe + 2 * (rT * rE) * xp * xe)) := by
  dsimp only
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

end V0026Cert
