import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

theorem v0038_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (xhw xhpi xhmu xheta xnw xnpi xnmu xneta
     xnextw xnextpi xnextmu xnexteta
     driftw driftpi driftmu drifteta
     zetaw zetapi zetamu zetaeta : ℝ) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * aD + Hdt * atau = uD ∧
      Hdt * aD + Htt * atau = utau ∧
      (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (xhw * (xnextw - xnw) + xhpi * (xnextpi - xnpi) +
        xhmu * (xnextmu - xnmu) + xheta * (xnexteta - xneta) -
        (xhw * driftw + xhpi * driftpi + xhmu * driftmu +
          xheta * drifteta) -
        (xhw * zetaw + xhpi * zetapi + xhmu * zetamu +
          xheta * zetaeta) =
      xhw * (xnextw - (xnw + driftw + zetaw)) +
        xhpi * (xnextpi - (xnpi + driftpi + zetapi)) +
        xhmu * (xnextmu - (xnmu + driftmu + zetamu)) +
        xheta * (xnexteta - (xneta + drifteta + zetaeta))) := by
  dsimp only
  constructor
  · constructor
    · field_simp [hdet]
      ring
    · constructor
      · field_simp [hdet]
        ring
      · have h2 : (2 : ℝ) * (Hdd * Htt - Hdt ^ 2) ≠ 0 := by
          exact mul_ne_zero (by norm_num) hdet
        field_simp [hdet, h2]
        ring
  · ring

end V0038Cert

end
