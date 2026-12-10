import DMFTFoundations

noncomputable section

namespace V0016Cert

open DMFTFoundations

def step05Compact
    (g1 g2 fw fp fm fe h11 h12 h22 uw1 uw2 up1 up2 um1 um2 ue1 ue2
     qww qwp qwm qwe qpp qpm qpe qmm qme qee : ℝ) : ℝ :=
  -(1 / 2) * (g1 * (h11 * g1 + h12 * g2 + uw1 * fw + up1 * fp + um1 * fm + ue1 * fe) +
    g2 * (h12 * g1 + h22 * g2 + uw2 * fw + up2 * fp + um2 * fm + ue2 * fe) +
    fw * (uw1 * g1 + uw2 * g2 + qww * fw + qwp * fp + qwm * fm + qwe * fe) +
    fp * (up1 * g1 + up2 * g2 + qwp * fw + qpp * fp + qpm * fm + qpe * fe) +
    fm * (um1 * g1 + um2 * g2 + qwm * fw + qpm * fp + qmm * fm + qme * fe) +
    fe * (ue1 * g1 + ue2 * g2 + qwe * fw + qpe * fp + qme * fm + qee * fe))

def step05Grouped
    (g1 g2 fw fp fm fe h11 h12 h22 uw1 uw2 up1 up2 um1 um2 ue1 ue2
     qww qwp qwm qwe qpp qpm qpe qmm qme qee : ℝ) : ℝ :=
  -(1 / 2) * (h11 * g1 ^ 2 + 2 * h12 * g1 * g2 + h22 * g2 ^ 2 +
    2 * uw1 * g1 * fw + 2 * uw2 * g2 * fw +
    2 * up1 * g1 * fp + 2 * up2 * g2 * fp +
    2 * um1 * g1 * fm + 2 * um2 * g2 * fm +
    2 * ue1 * g1 * fe + 2 * ue2 * g2 * fe +
    qww * fw ^ 2 + qpp * fp ^ 2 + qmm * fm ^ 2 + qee * fe ^ 2 +
    2 * qwp * fw * fp + 2 * qwm * fw * fm + 2 * qwe * fw * fe +
    2 * qpm * fp * fm + 2 * qpe * fp * fe + 2 * qme * fm * fe)

def step05QSub
    (qww qwp qwm qwe qpp qpm qpe qmm qme qee
     kc ka km epsf gw gp gm : ℝ) : ℝ :=
  qww * (kc * gw) ^ 2 + qpp * (ka * gp) ^ 2 + qmm * (km * gm) ^ 2 + qee * epsf ^ 2 +
    2 * qwp * (kc * gw) * (ka * gp) + 2 * qwm * (kc * gw) * (km * gm) +
    2 * qwe * (kc * gw) * epsf + 2 * qpm * (ka * gp) * (km * gm) +
    2 * qpe * (ka * gp) * epsf + 2 * qme * (km * gm) * epsf

def step05QFactored
    (qww qwp qwm qwe qpp qpm qpe qmm qme qee
     kc ka km epsf gw gp gm : ℝ) : ℝ :=
  kc ^ 2 * qww * gw ^ 2 + ka ^ 2 * qpp * gp ^ 2 + km ^ 2 * qmm * gm ^ 2 + qee * epsf ^ 2 +
    2 * kc * ka * qwp * gw * gp + 2 * kc * km * qwm * gw * gm +
    2 * kc * epsf * qwe * gw + 2 * ka * km * qpm * gp * gm +
    2 * ka * epsf * qpe * gp + 2 * km * epsf * qme * gm

theorem v0016_step05_grouped_order_parameters
    (g1 g2 fw fp fm fe h11 h12 h22 uw1 uw2 up1 up2 um1 um2 ue1 ue2
     qww qwp qwm qwe qpp qpm qpe qmm qme qee
     kc ka km epsf gw gp gm : ℝ) :
    step05Compact g1 g2 fw fp fm fe h11 h12 h22 uw1 uw2 up1 up2 um1 um2 ue1 ue2
        qww qwp qwm qwe qpp qpm qpe qmm qme qee =
      step05Grouped g1 g2 fw fp fm fe h11 h12 h22 uw1 uw2 up1 up2 um1 um2 ue1 ue2
        qww qwp qwm qwe qpp qpm qpe qmm qme qee ∧
    ((kc * gw) * (ka * gp) = (kc * ka) * (gw * gp)) ∧
    step05QSub qww qwp qwm qwe qpp qpm qpe qmm qme qee kc ka km epsf gw gp gm =
      step05QFactored qww qwp qwm qwe qpp qpm qpe qmm qme qee kc ka km epsf gw gp gm := by
  constructor
  · unfold step05Compact step05Grouped
    ring
  · constructor
    · ring
    · unfold step05QSub step05QFactored
      ring

end V0016Cert
