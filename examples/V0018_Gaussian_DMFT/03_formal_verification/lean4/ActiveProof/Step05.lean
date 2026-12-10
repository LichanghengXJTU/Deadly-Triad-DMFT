import DMFTFoundations

noncomputable section

namespace V0018Cert

open DMFTFoundations

private def step05_Scompact
    (J1 J2 J3 Fw Fpi Fmu : ℝ)
    (HDD HDt HDS Htt HtS HSS : ℝ)
    (UwD Uwt UwS UpiD Upit UpiS UmuD Umut UmuS : ℝ)
    (Qww Qwpi Qwmu Qpipi Qpimu Qmumu : ℝ) : ℝ :=
  -(1 / 2) *
    (HDD * J1 ^ 2 + Htt * J2 ^ 2 + HSS * J3 ^ 2
      + 2 * HDt * J1 * J2 + 2 * HDS * J1 * J3 + 2 * HtS * J2 * J3
      + 2 * Fw * (UwD * J1 + Uwt * J2 + UwS * J3)
      + 2 * Fpi * (UpiD * J1 + Upit * J2 + UpiS * J3)
      + 2 * Fmu * (UmuD * J1 + Umut * J2 + UmuS * J3)
      + Qww * Fw ^ 2 + Qpipi * Fpi ^ 2 + Qmumu * Fmu ^ 2
      + 2 * Qwpi * Fw * Fpi + 2 * Qwmu * Fw * Fmu + 2 * Qpimu * Fpi * Fmu)

private def step05_Sgrouped
    (J1 J2 J3 Fw Fpi Fmu : ℝ)
    (HDD HDt HDS Htt HtS HSS : ℝ)
    (UwD Uwt UwS UpiD Upit UpiS UmuD Umut UmuS : ℝ)
    (Qww Qwpi Qwmu Qpipi Qpimu Qmumu : ℝ) : ℝ :=
  -(1 / 2) *
    (J1 * (HDD * J1 + HDt * J2 + HDS * J3)
      + J2 * (HDt * J1 + Htt * J2 + HtS * J3)
      + J3 * (HDS * J1 + HtS * J2 + HSS * J3)
      + 2 * (J1 * (UwD * Fw + UpiD * Fpi + UmuD * Fmu)
        + J2 * (Uwt * Fw + Upit * Fpi + Umut * Fmu)
        + J3 * (UwS * Fw + UpiS * Fpi + UmuS * Fmu))
      + (Fw * (Qww * Fw + Qwpi * Fpi + Qwmu * Fmu)
        + Fpi * (Qwpi * Fw + Qpipi * Fpi + Qpimu * Fmu)
        + Fmu * (Qwmu * Fw + Qpimu * Fpi + Qmumu * Fmu)))

theorem v0018_step05_grouped_order_parameters
    (J1 J2 J3 Fw Fpi Fmu : ℝ)
    (HDD HDt HDS Htt HtS HSS : ℝ)
    (UwD Uwt UwS UpiD Upit UpiS UmuD Umut UmuS : ℝ)
    (Qww Qwpi Qwmu Qpipi Qpimu Qmumu : ℝ)
    (kc ka Gw Gpi : ℝ) :
    step05_Scompact J1 J2 J3 Fw Fpi Fmu HDD HDt HDS Htt HtS HSS
        UwD Uwt UwS UpiD Upit UpiS UmuD Umut UmuS
        Qww Qwpi Qwmu Qpipi Qpimu Qmumu
      = step05_Sgrouped J1 J2 J3 Fw Fpi Fmu HDD HDt HDS Htt HtS HSS
        UwD Uwt UwS UpiD Upit UpiS UmuD Umut UmuS
        Qww Qwpi Qwmu Qpipi Qpimu Qmumu
    ∧ (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi) := by
  constructor
  · unfold step05_Scompact step05_Sgrouped
    ring
  · ring

end V0018Cert

end
