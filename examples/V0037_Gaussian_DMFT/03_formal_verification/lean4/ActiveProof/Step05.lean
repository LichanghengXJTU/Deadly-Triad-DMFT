import DMFTFoundations

noncomputable section

namespace V0037Cert

open DMFTFoundations

theorem v0037_step05_grouped_order_parameters
    (kc ka Gw Gpi Gm Geta epsf : ℝ)
    (qww qwp qwm qweta qpp qpm qpeta qmm qmeta qetaeta : ℝ)
    (Jw Jp Jm Jeta Fw Fp Fm Feta : ℝ)
    (Hww Hwp Hwm Hweta Hpp Hpm Hpeta Hmm Hmeta Hetaeta : ℝ)
    (Uww Uwp Uwm Uweta Upw Upp Upm Upeta
     Umw Ump Umm Umeta Uetaw Uetap Uetam Uetaeta : ℝ)
    (Qww Qwp Qwm Qweta Qpp Qpm Qpeta Qmm Qmeta Qetaeta : ℝ) :
    ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) ∧
    (qww * (kc * Gw) ^ 2 + 2 * qwp * (kc * Gw) * (ka * Gpi)
       + 2 * qwm * (kc * Gw) * Gm + 2 * qweta * (kc * Gw) * (epsf * Geta)
       + qpp * (ka * Gpi) ^ 2 + 2 * qpm * (ka * Gpi) * Gm
       + 2 * qpeta * (ka * Gpi) * (epsf * Geta)
       + qmm * Gm ^ 2 + 2 * qmeta * Gm * (epsf * Geta)
       + qetaeta * (epsf * Geta) ^ 2
     =
     kc ^ 2 * qww * Gw ^ 2 + 2 * (kc * ka) * qwp * Gw * Gpi
       + 2 * kc * qwm * Gw * Gm + 2 * (kc * epsf) * qweta * Gw * Geta
       + ka ^ 2 * qpp * Gpi ^ 2 + 2 * ka * qpm * Gpi * Gm
       + 2 * (ka * epsf) * qpeta * Gpi * Geta
       + qmm * Gm ^ 2 + 2 * epsf * qmeta * Gm * Geta
       + epsf ^ 2 * qetaeta * Geta ^ 2) ∧
    (Jw ^ 2 * Hww + Jp ^ 2 * Hpp + Jm ^ 2 * Hmm + Jeta ^ 2 * Hetaeta
       + 2 * Jw * Jp * Hwp + 2 * Jw * Jm * Hwm + 2 * Jw * Jeta * Hweta
       + 2 * Jp * Jm * Hpm + 2 * Jp * Jeta * Hpeta + 2 * Jm * Jeta * Hmeta
       + 2 * (Jw * (Uww * Fw + Uwp * Fp + Uwm * Fm + Uweta * Feta)
            + Jp * (Upw * Fw + Upp * Fp + Upm * Fm + Upeta * Feta)
            + Jm * (Umw * Fw + Ump * Fp + Umm * Fm + Umeta * Feta)
            + Jeta * (Uetaw * Fw + Uetap * Fp + Uetam * Fm + Uetaeta * Feta))
       + Qww * Fw ^ 2 + Qpp * Fp ^ 2 + Qmm * Fm ^ 2 + Qetaeta * Feta ^ 2
       + 2 * Qwp * Fw * Fp + 2 * Qwm * Fw * Fm + 2 * Qweta * Fw * Feta
       + 2 * Qpm * Fp * Fm + 2 * Qpeta * Fp * Feta + 2 * Qmeta * Fm * Feta
     =
     Jw * (Hww * Jw + Hwp * Jp + Hwm * Jm + Hweta * Jeta)
       + Jp * (Hwp * Jw + Hpp * Jp + Hpm * Jm + Hpeta * Jeta)
       + Jm * (Hwm * Jw + Hpm * Jp + Hmm * Jm + Hmeta * Jeta)
       + Jeta * (Hweta * Jw + Hpeta * Jp + Hmeta * Jm + Hetaeta * Jeta)
       + 2 * (Jw * (Uww * Fw + Uwp * Fp + Uwm * Fm + Uweta * Feta)
            + Jp * (Upw * Fw + Upp * Fp + Upm * Fm + Upeta * Feta)
            + Jm * (Umw * Fw + Ump * Fp + Umm * Fm + Umeta * Feta)
            + Jeta * (Uetaw * Fw + Uetap * Fp + Uetam * Fm + Uetaeta * Feta))
       + (Qww * Fw ^ 2 + Qpp * Fp ^ 2 + Qmm * Fm ^ 2 + Qetaeta * Feta ^ 2
          + 2 * Qwp * Fw * Fp + 2 * Qwm * Fw * Fm + 2 * Qweta * Fw * Feta
          + 2 * Qpm * Fp * Fm + 2 * Qpeta * Fp * Feta + 2 * Qmeta * Fm * Feta)) := by
  constructor
  · ring
  · constructor
    · ring
    · ring

end V0037Cert

end
