import DMFTFoundations

noncomputable section

namespace V0021Cert

open DMFTFoundations

theorem v0021_step05_grouped_order_parameters
    (hDD hDt hTt : ℝ)
    (uWD uWt uPD uPt uMD uMt uED uEt : ℝ)
    (qWW qPP qMM qEE qWP qWM qWE qPM qPE qME : ℝ)
    (x1 x2 jW jP jM jE : ℝ)
    (kc ka kmu epsf gW gPi gMu gEta : ℝ)
    (qWWn qWPn qPPn qWMun qPMun qMMun qWEn qPEn qMEn qEEn : ℝ) :
    ((-(1 / 2)) * (hDD * x1 * x1 + hDt * x1 * x2 + hDt * x2 * x1
      + hTt * x2 * x2
      + 2 * (uWD * jW * x1 + uWt * jW * x2
        + uPD * jP * x1 + uPt * jP * x2
        + uMD * jM * x1 + uMt * jM * x2
        + uED * jE * x1 + uEt * jE * x2)
      + qWW * jW * jW + qPP * jP * jP + qMM * jM * jM + qEE * jE * jE
      + qWP * jW * jP + qWP * jP * jW
      + qWM * jW * jM + qWM * jM * jW
      + qWE * jW * jE + qWE * jE * jW
      + qPM * jP * jM + qPM * jM * jP
      + qPE * jP * jE + qPE * jE * jP
      + qME * jM * jE + qME * jE * jM)) =
    ((-(1 / 2)) * (hDD * x1 ^ 2 + 2 * hDt * x1 * x2 + hTt * x2 ^ 2
      + 2 * (uWD * jW * x1 + uWt * jW * x2
        + uPD * jP * x1 + uPt * jP * x2
        + uMD * jM * x1 + uMt * jM * x2
        + uED * jE * x1 + uEt * jE * x2)
      + qWW * jW ^ 2 + qPP * jP ^ 2 + qMM * jM ^ 2 + qEE * jE ^ 2
      + 2 * qWP * jW * jP + 2 * qWM * jW * jM + 2 * qWE * jW * jE
      + 2 * qPM * jP * jM + 2 * qPE * jP * jE + 2 * qME * jM * jE)) ∧
    ((kc * gW) * (ka * gPi) = (kc * ka) * (gW * gPi)) ∧
    (qWWn * (kc * gW) ^ 2 + 2 * qWPn * (kc * gW) * (ka * gPi)
      + qPPn * (ka * gPi) ^ 2
      + 2 * qWMun * (kc * gW) * (kmu * gMu)
      + 2 * qPMun * (ka * gPi) * (kmu * gMu)
      + qMMun * (kmu * gMu) ^ 2
      + 2 * qWEn * (kc * gW) * (epsf * gEta)
      + 2 * qPEn * (ka * gPi) * (epsf * gEta)
      + 2 * qMEn * (kmu * gMu) * (epsf * gEta)
      + qEEn * (epsf * gEta) ^ 2) =
    (kc ^ 2 * qWWn * gW ^ 2 + 2 * kc * ka * qWPn * gW * gPi
      + ka ^ 2 * qPPn * gPi ^ 2
      + 2 * kc * kmu * qWMun * gW * gMu
      + 2 * ka * kmu * qPMun * gPi * gMu
      + kmu ^ 2 * qMMun * gMu ^ 2
      + 2 * kc * epsf * qWEn * gW * gEta
      + 2 * ka * epsf * qPEn * gPi * gEta
      + 2 * kmu * epsf * qMEn * gMu * gEta
      + epsf ^ 2 * qEEn * gEta ^ 2) := by
  constructor
  · ring
  · constructor
    · ring
    · ring

end V0021Cert
