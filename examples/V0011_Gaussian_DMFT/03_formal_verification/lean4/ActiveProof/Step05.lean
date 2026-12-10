import DMFTFoundations

noncomputable section

namespace V0011Cert

open DMFTFoundations

def Scompact (Kdd Kdt Ktt kc ka km uwD uwT upD upT umD umT
    qww qwp qwm qpp qpm qmm hD hT Gw Gp Gm : ℝ) : ℝ :=
  -(1 / 2) * (
    Kdd * hD ^ 2
    + 2 * Kdt * hD * hT
    + 2 * (kc * uwD) * hD * Gw
    + 2 * (ka * upD) * hD * Gp
    + 2 * (km * umD) * hD * Gm
    + Ktt * hT ^ 2
    + 2 * (kc * uwT) * hT * Gw
    + 2 * (ka * upT) * hT * Gp
    + 2 * (km * umT) * hT * Gm
    + (kc ^ 2 * qww) * Gw ^ 2
    + 2 * (kc * ka * qwp) * Gw * Gp
    + 2 * (kc * km * qwm) * Gw * Gm
    + (ka ^ 2 * qpp) * Gp ^ 2
    + 2 * (ka * km * qpm) * Gp * Gm
    + (km ^ 2 * qmm) * Gm ^ 2)

def Sgrouped (Kdd Kdt Ktt kc ka km uwD uwT upD upT umD umT
    qww qwp qwm qpp qpm qmm hD hT Gw Gp Gm : ℝ) : ℝ :=
  -(1 / 2) * (
    Kdd * hD ^ 2
    + 2 * Kdt * hD * hT
    + Ktt * hT ^ 2
    + 2 * (kc * uwD) * Gw * hD
    + 2 * (kc * uwT) * Gw * hT
    + 2 * (ka * upD) * Gp * hD
    + 2 * (ka * upT) * Gp * hT
    + 2 * (km * umD) * Gm * hD
    + 2 * (km * umT) * Gm * hT
    + (kc ^ 2 * qww) * Gw ^ 2
    + 2 * (kc * ka * qwp) * Gw * Gp
    + 2 * (kc * km * qwm) * Gw * Gm
    + (ka ^ 2 * qpp) * Gp ^ 2
    + 2 * (ka * km * qpm) * Gp * Gm
    + (km ^ 2 * qmm) * Gm ^ 2)

def Qform (kc ka km Gw Gp Gm qww qwp qwm qpp qpm qmm : ℝ) : ℝ :=
  qww * (kc * Gw) ^ 2
  + 2 * qwp * (kc * Gw) * (ka * Gp)
  + 2 * qwm * (kc * Gw) * (km * Gm)
  + qpp * (ka * Gp) ^ 2
  + 2 * qpm * (ka * Gp) * (km * Gm)
  + qmm * (km * Gm) ^ 2

def Qfactored (kc ka km Gw Gp Gm qww qwp qwm qpp qpm qmm : ℝ) : ℝ :=
  kc ^ 2 * qww * Gw ^ 2
  + 2 * kc * ka * qwp * Gw * Gp
  + 2 * kc * km * qwm * Gw * Gm
  + ka ^ 2 * qpp * Gp ^ 2
  + 2 * ka * km * qpm * Gp * Gm
  + km ^ 2 * qmm * Gm ^ 2

theorem v0011_step05_grouped_order_parameters
    (Kdd Kdt Ktt kc ka km uwD uwT upD upT umD umT
      qww qwp qwm qpp qpm qmm hD hT Gw Gp Gm : ℝ) :
    (Scompact Kdd Kdt Ktt kc ka km uwD uwT upD upT umD umT
        qww qwp qwm qpp qpm qmm hD hT Gw Gp Gm =
      Sgrouped Kdd Kdt Ktt kc ka km uwD uwT upD upT umD umT
        qww qwp qwm qpp qpm qmm hD hT Gw Gp Gm) ∧
    ((Qform kc ka km Gw Gp Gm qww qwp qwm qpp qpm qmm =
      Qfactored kc ka km Gw Gp Gm qww qwp qwm qpp qpm qmm) ∧
      ((kc * Gw) * (ka * Gp) = (kc * ka) * (Gw * Gp))) := by
  constructor
  · unfold Scompact Sgrouped
    ring
  · constructor
    · unfold Qform Qfactored
      ring
    · ring

end V0011Cert
