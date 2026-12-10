import DMFTFoundations

noncomputable section

namespace V0014Cert

open DMFTFoundations

theorem v0014_step08_dual_hst_and_langevin_grouping
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xw Xp Xm Xe Driftw Driftp Driftm Drifte
     zetaw zetap zetam zetae
     Xhatw Xhatp Xhatm Xhate
     Xnextw Xnextp Xnextm Xnexte : ℝ) :
    (Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      Hdt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = uD) ∧
    ((Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
      Htt * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) = utau) ∧
      ((uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
          (Hdd * Htt - Hdt ^ 2)) ∧
        (Xhatw * (Xnextw - Xw) + Xhatp * (Xnextp - Xp) +
          Xhatm * (Xnextm - Xm) + Xhate * (Xnexte - Xe) -
          (Xhatw * Driftw + Xhatp * Driftp + Xhatm * Driftm + Xhate * Drifte) -
          (Xhatw * zetaw + Xhatp * zetap + Xhatm * zetam + Xhate * zetae) =
          Xhatw * (Xnextw - (Xw + Driftw + zetaw)) +
          Xhatp * (Xnextp - (Xp + Driftp + zetap)) +
          Xhatm * (Xnextm - (Xm + Driftm + zetam)) +
          Xhate * (Xnexte - (Xe + Drifte + zetae))))) := by
  have hd : Hdd * Htt - Hdt ^ 2 ≠ 0 := hdet
  constructor
  · field_simp [hd]
    ring
  constructor
  · field_simp [hd]
    ring
  constructor
  · field_simp [hd]
    ring
  · ring

end V0014Cert
