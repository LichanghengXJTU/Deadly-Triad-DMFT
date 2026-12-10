import DMFTFoundations

noncomputable section

namespace V0029Cert

open DMFTFoundations

private def step05_Scompact
    (HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
     Qww Qwp Qpp Qwmu Qpmu Qmumu Jd Jt Jw Jp Jmu Fw Fp Fmu : ℝ) : ℝ :=
  -(1 / 2) * (HDD * Jd ^ 2 + HDt * Jd * Jt + HDt * Jt * Jd + Htt * Jt ^ 2)
  + (UwD * Jw * Jd + UpD * Jp * Jd + UmuD * Jmu * Jd
      + Uwt * Jw * Jt + Upt * Jp * Jt + Umut * Jmu * Jt)
  + (1 / 2) * (Qww * Fw ^ 2 + Qwp * Fw * Fp + Qwmu * Fw * Fmu
      + Qwp * Fp * Fw + Qpp * Fp ^ 2 + Qpmu * Fp * Fmu
      + Qwmu * Fmu * Fw + Qpmu * Fmu * Fp + Qmumu * Fmu ^ 2)

private def step05_Sgrouped
    (HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
     Qww Qwp Qpp Qwmu Qpmu Qmumu Jd Jt Jw Jp Jmu Fw Fp Fmu : ℝ) : ℝ :=
  -(1 / 2) * (Jd * (HDD * Jd + HDt * Jt) + Jt * (HDt * Jd + Htt * Jt))
  + (Jd * (UwD * Jw + UpD * Jp + UmuD * Jmu)
      + Jt * (Uwt * Jw + Upt * Jp + Umut * Jmu))
  + (1 / 2) * (Fw * (Qww * Fw + Qwp * Fp + Qwmu * Fmu)
      + Fp * (Qwp * Fw + Qpp * Fp + Qpmu * Fmu)
      + Fmu * (Qwmu * Fw + Qpmu * Fp + Qmumu * Fmu))

private def step05_Qscaled
    (Qww Qwp Qpp Qwmu Qpmu Qmumu kc ka kmu Gw Gpi Gmu : ℝ) : ℝ :=
  Qww * (kc * Gw) ^ 2 + 2 * Qwp * (kc * Gw) * (ka * Gpi)
    + Qpp * (ka * Gpi) ^ 2 + 2 * Qwmu * (kc * Gw) * (kmu * Gmu)
    + 2 * Qpmu * (ka * Gpi) * (kmu * Gmu)
    + Qmumu * (kmu * Gmu) ^ 2

private def step05_Qgrouped
    (Qww Qwp Qpp Qwmu Qpmu Qmumu kc ka kmu Gw Gpi Gmu : ℝ) : ℝ :=
  (kc * Gw) * (Qww * (kc * Gw) + Qwp * (ka * Gpi) + Qwmu * (kmu * Gmu))
    + (ka * Gpi) * (Qwp * (kc * Gw) + Qpp * (ka * Gpi) + Qpmu * (kmu * Gmu))
    + (kmu * Gmu) * (Qwmu * (kc * Gw) + Qpmu * (ka * Gpi) + Qmumu * (kmu * Gmu))

theorem v0029_step05_grouped_order_parameters
    (kc ka kmu Gw Gpi Gmu HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
     Qww Qwp Qpp Qwmu Qpmu Qmumu Jd Jt Jw Jp Jmu : ℝ) :
    ((kc * Gw) * (ka * Gpi),
     step05_Scompact HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
       Qww Qwp Qpp Qwmu Qpmu Qmumu Jd Jt Jw Jp Jmu
       (kc * Gw) (ka * Gpi) (kmu * Gmu),
     step05_Qscaled Qww Qwp Qpp Qwmu Qpmu Qmumu kc ka kmu Gw Gpi Gmu,
     (kc * Gw) ^ 2 * (ka * Gpi) ^ 2)
    =
    ((kc * ka) * (Gw * Gpi),
     step05_Sgrouped HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
       Qww Qwp Qpp Qwmu Qpmu Qmumu Jd Jt Jw Jp Jmu
       (kc * Gw) (ka * Gpi) (kmu * Gmu),
     step05_Qgrouped Qww Qwp Qpp Qwmu Qpmu Qmumu kc ka kmu Gw Gpi Gmu,
     ((kc * ka) * (Gw * Gpi)) ^ 2) := by
  apply Prod.ext
  · ring
  apply Prod.ext
  · unfold step05_Scompact step05_Sgrouped
    ring
  apply Prod.ext
  · unfold step05_Qscaled step05_Qgrouped
    ring
  · ring

end V0029Cert
