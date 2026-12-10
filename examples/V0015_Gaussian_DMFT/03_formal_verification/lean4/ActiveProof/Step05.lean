import DMFTFoundations

noncomputable section

namespace V0015Cert

open DMFTFoundations

theorem v0015_step05_grouped_order_parameters
    (hDD hDt htt uWD uWT uPD uPT qWW qPP qWP : ℝ)
    (jW jP jM jE : ℝ)
    (kc ka kmu keta Gw Gpi Gmu Geta : ℝ) :
    (-(1 / 2) * (qWW * jW ^ 2 + qPP * jP ^ 2 + hDD * jM ^ 2 + htt * jE ^ 2 +
        2 * qWP * jW * jP + 2 * uWD * jW * jM + 2 * uWT * jW * jE +
        2 * uPD * jP * jM + 2 * uPT * jP * jE + 2 * hDt * jM * jE) =
      (-(1 / 2) * (hDD * jM ^ 2 + 2 * hDt * jM * jE + htt * jE ^ 2) -
        (uWD * jW * jM + uWT * jW * jE + uPD * jP * jM + uPT * jP * jE) -
        (1 / 2) * (qWW * jW ^ 2 + qPP * jP ^ 2 + 2 * qWP * jW * jP))) ∧
    ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) ∧
    ((kc * Gw + ka * Gpi + kmu * Gmu + keta * Geta) ^ 2 =
      kc ^ 2 * Gw ^ 2 + ka ^ 2 * Gpi ^ 2 + kmu ^ 2 * Gmu ^ 2 + keta ^ 2 * Geta ^ 2 +
        2 * (kc * Gw) * (ka * Gpi) + 2 * (kc * Gw) * (kmu * Gmu) +
        2 * (kc * Gw) * (keta * Geta) + 2 * (ka * Gpi) * (kmu * Gmu) +
        2 * (ka * Gpi) * (keta * Geta) + 2 * (kmu * Gmu) * (keta * Geta)) := by
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · ring

end V0015Cert
