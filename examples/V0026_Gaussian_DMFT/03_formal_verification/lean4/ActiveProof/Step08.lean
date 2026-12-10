import DMFTFoundations

noncomputable section

namespace V0026Cert

open DMFTFoundations

theorem v0026_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xw Xpi Xmu Xeta Xnextw Xnextpi Xnextmu Xnexteta
      Xhatw Xhatpi Xhatmu Xhateta Dw Dpi Dmu Deta zw zpi zmu zeta : ℝ) :
    (let detH := Hdd * Htt - Hdt ^ 2;
     let aD := (Htt * uD - Hdt * utau) / detH;
     let atau := (-Hdt * uD + Hdd * utau) / detH;
     Hdd * aD + Hdt * atau = uD ∧
     Hdt * aD + Htt * atau = utau ∧
     (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
    ∧
    (Xhatw * (Xnextw - Xw - Dw - zw) +
      Xhatpi * (Xnextpi - Xpi - Dpi - zpi) +
      Xhatmu * (Xnextmu - Xmu - Dmu - zmu) +
      Xhateta * (Xnexteta - Xeta - Deta - zeta)
      =
      Xhatw * (Xnextw - (Xw + Dw + zw)) +
      Xhatpi * (Xnextpi - (Xpi + Dpi + zpi)) +
      Xhatmu * (Xnextmu - (Xmu + Dmu + zmu)) +
      Xhateta * (Xnexteta - (Xeta + Deta + zeta))) := by
  constructor
  · dsimp only
    constructor
    · field_simp [hdet]
      ring
    · constructor
      · field_simp [hdet]
        ring
      · field_simp [hdet]
        ring
  · ring

end V0026Cert
