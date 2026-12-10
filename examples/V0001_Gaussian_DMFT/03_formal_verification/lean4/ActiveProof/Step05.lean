import DMFTFoundations

noncomputable section

namespace V0001Cert

open DMFTFoundations

theorem v0001_step05_grouped_order_parameters
    (kc ka Gw Gpi : ℝ)
    (Jd Jt Fw Fpi : ℝ)
    (Kdd Kdt Ktt Kwd Kwt Kpd Kpt : ℝ)
    (Cdd Cdt Ctt : ℝ)
    (Gwd Gwt Gpd Gpt Gww Gwp Gpp : ℝ)
    (Cww Cwp Cpp : ℝ) :
    ((-(1 / 2) * (Kdd * Cdd * Jd ^ 2 + Kdt * Cdt * Jd * Jt + Kdt * Cdt * Jt * Jd + Ktt * Ctt * Jt ^ 2)
        - (Kwd * Gwd * Jd + Kwt * Gwt * Jt) * Fw
        - (Kpd * Gpd * Jd + Kpt * Gpt * Jt) * Fpi
        - (1 / 2) * (Gww * Cww * Fw ^ 2 + Gwp * Cwp * Fw * Fpi + Gwp * Cwp * Fpi * Fw + Gpp * Cpp * Fpi ^ 2))
      =
      (-(1 / 2) * ((Kdd * Cdd) * Jd ^ 2 + 2 * ((Kdt * Cdt) * Jd * Jt) + (Ktt * Ctt) * Jt ^ 2)
        - (((Kwd * Gwd) * Jd + (Kwt * Gwt) * Jt) * Fw)
        - (((Kpd * Gpd) * Jd + (Kpt * Gpt) * Jt) * Fpi)
        - (1 / 2) * ((Gww * Cww) * Fw ^ 2 + 2 * ((Gwp * Cwp) * Fw * Fpi) + (Gpp * Cpp) * Fpi ^ 2))) ∧
    (((kc * Gw) * (ka * Gpi)) = ((kc * ka) * (Gw * Gpi))) := by
  constructor
  · ring
  · ring

end V0001Cert
