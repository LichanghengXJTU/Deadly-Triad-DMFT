import DMFTFoundations

noncomputable section

namespace V0012Cert

open DMFTFoundations

theorem v0012_step08_dual_hst_and_langevin_grouping
    (N M : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (xhw xhp xhm xhe : ℝ)
    (xnw xnp xnm xne : ℝ)
    (xnextw xnextp xnextm xnexte : ℝ)
    (dw dp dm de : ℝ)
    (zw zp zm ze : ℝ) :
    ( ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) * uD
        + ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) * utau
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
          / (Hdd * Htt - Hdt ^ 2) )
    ∧
    ( xhw * (xnextw - xnw) - xhw * dw - xhw * zw
        + xhp * (xnextp - xnp) - xhp * dp - xhp * zp
        + xhm * (xnextm - xnm) - xhm * dm - xhm * zm
        + xhe * (xnexte - xne) - xhe * de - xhe * ze
      = xhw * (xnextw - (xnw + dw + zw))
        + xhp * (xnextp - (xnp + dp + zp))
        + xhm * (xnextm - (xnm + dm + zm))
        + xhe * (xnexte - (xne + de + ze)) ) := by
  constructor
  · field_simp [hdet]
    ring
  · ring

end V0012Cert

end
