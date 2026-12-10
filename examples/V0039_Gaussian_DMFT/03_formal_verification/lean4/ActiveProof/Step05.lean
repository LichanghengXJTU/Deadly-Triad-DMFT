import DMFTFoundations

noncomputable section

namespace V0039Cert

open DMFTFoundations

theorem v0039_step05_grouped_order_parameters
    (HDD HDt Htt UwD UwT UpD UpT UeD UeT Qww Qpp Qmm Qwp Qwm Qwe Qpm Qpe Qme Qee
      JD Jt Qw Qp Qe kc ka km ke Gw Gp Gm Ge : ℝ)
    (hww : Qww = kc ^ 2)
    (hpp : Qpp = ka ^ 2)
    (hmm : Qmm = km ^ 2)
    (hee : Qee = ke ^ 2)
    (hwp : Qwp = kc * ka)
    (hwm : Qwm = kc * km)
    (hwe : Qwe = kc * ke)
    (hpm : Qpm = ka * km)
    (hpe : Qpe = ka * ke)
    (hme : Qme = km * ke) :
    (-(1 / 2) *
      (HDD * JD * JD + Htt * Jt * Jt + Qww * Qw * Qw + Qpp * Qp * Qp + Qee * Qe * Qe
       + 2 * HDt * JD * Jt + 2 * UwD * JD * Qw + 2 * UpD * JD * Qp
       + 2 * UeD * JD * Qe + 2 * UwT * Jt * Qw + 2 * UpT * Jt * Qp
       + 2 * UeT * Jt * Qe + 2 * Qwp * Qw * Qp + 2 * Qwe * Qw * Qe
       + 2 * Qpe * Qp * Qe))
    =
    (-(1 / 2) *
      (HDD * JD ^ 2 + Htt * Jt ^ 2 + Qww * Qw ^ 2 + Qpp * Qp ^ 2 + Qee * Qe ^ 2
       + 2 * HDt * JD * Jt + 2 * UwD * JD * Qw + 2 * UpD * JD * Qp
       + 2 * UeD * JD * Qe + 2 * UwT * Jt * Qw + 2 * UpT * Jt * Qp
       + 2 * UeT * Jt * Qe + 2 * Qwp * Qw * Qp + 2 * Qwe * Qw * Qe
       + 2 * Qpe * Qp * Qe))
    ∧
    ((kc * Gw) * (ka * Gp) = (kc * ka) * (Gw * Gp))
    ∧
    (Qww * Gw ^ 2 + Qpp * Gp ^ 2 + Qmm * Gm ^ 2 + Qee * Ge ^ 2
      + 2 * Qwp * Gw * Gp + 2 * Qwm * Gw * Gm + 2 * Qwe * Gw * Ge
      + 2 * Qpm * Gp * Gm + 2 * Qpe * Gp * Ge + 2 * Qme * Gm * Ge
      =
      (kc * Gw + ka * Gp + km * Gm + ke * Ge) ^ 2) := by
  constructor
  · ring
  constructor
  · ring
  · rw [hww, hpp, hmm, hee, hwp, hwm, hwe, hpm, hpe, hme]
    ring

end V0039Cert
