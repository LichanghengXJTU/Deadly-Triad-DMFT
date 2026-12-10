import DMFTFoundations

noncomputable section

namespace V0010Cert

open DMFTFoundations

def step05_qform5
    (K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55
     Dcurr Tcurr Gw Gpi Gmu kc ka km : ℝ) : ℝ :=
  K11 * Dcurr ^ 2
    + 2 * K12 * Dcurr * Tcurr
    + 2 * K13 * Dcurr * (kc * Gw)
    + 2 * K14 * Dcurr * (ka * Gpi)
    + 2 * K15 * Dcurr * (km * Gmu)
    + K22 * Tcurr ^ 2
    + 2 * K23 * Tcurr * (kc * Gw)
    + 2 * K24 * Tcurr * (ka * Gpi)
    + 2 * K25 * Tcurr * (km * Gmu)
    + K33 * (kc * Gw) ^ 2
    + 2 * K34 * (kc * Gw) * (ka * Gpi)
    + 2 * K35 * (kc * Gw) * (km * Gmu)
    + K44 * (ka * Gpi) ^ 2
    + 2 * K45 * (ka * Gpi) * (km * Gmu)
    + K55 * (km * Gmu) ^ 2

def step05_S_grouped
    (K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55
     Dcurr Tcurr Gw Gpi Gmu kc ka km : ℝ) : ℝ :=
  -(1 / 2) * (
    K11 * Dcurr ^ 2
    + 2 * K12 * Dcurr * Tcurr
    + K22 * Tcurr ^ 2
    + 2 * (kc * K13) * Dcurr * Gw
    + 2 * (ka * K14) * Dcurr * Gpi
    + 2 * (km * K15) * Dcurr * Gmu
    + 2 * (kc * K23) * Tcurr * Gw
    + 2 * (ka * K24) * Tcurr * Gpi
    + 2 * (km * K25) * Tcurr * Gmu
    + (kc ^ 2 * K33) * Gw ^ 2
    + 2 * (kc * ka * K34) * Gw * Gpi
    + 2 * (kc * km * K35) * Gw * Gmu
    + (ka ^ 2 * K44) * Gpi ^ 2
    + 2 * (ka * km * K45) * Gpi * Gmu
    + (km ^ 2 * K55) * Gmu ^ 2
  )

def step05_S_compact
    (K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55
     Dcurr Tcurr Gw Gpi Gmu kc ka km : ℝ) : ℝ :=
  -(1 / 2) *
    step05_qform5 K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55
      Dcurr Tcurr Gw Gpi Gmu kc ka km

def step05_noise_compact (QwwRaw QwpRaw QppRaw Fw Fpi : ℝ) : ℝ :=
  -(1 / 2) * (QwwRaw * Fw ^ 2 + 2 * QwpRaw * Fw * Fpi + QppRaw * Fpi ^ 2)

def step05_noise_blocked (QwwRaw QwpRaw QppRaw kc ka Gw Gpi : ℝ) : ℝ :=
  -(1 / 2) * (
    (kc ^ 2 * QwwRaw) * Gw ^ 2
    + 2 * (kc * ka * QwpRaw) * Gw * Gpi
    + (ka ^ 2 * QppRaw) * Gpi ^ 2
  )

theorem v0010_step05_grouped_order_parameters
    (K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55
     QwwRaw QwpRaw QppRaw Dcurr Tcurr Gw Gpi Gmu kc ka km : ℝ) :
    step05_S_compact K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55
      Dcurr Tcurr Gw Gpi Gmu kc ka km =
    step05_S_grouped K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55
      Dcurr Tcurr Gw Gpi Gmu kc ka km ∧
    (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi) ∧
    step05_noise_compact QwwRaw QwpRaw QppRaw (kc * Gw) (ka * Gpi) =
      step05_noise_blocked QwwRaw QwpRaw QppRaw kc ka Gw Gpi := by
  constructor
  · unfold step05_S_compact step05_qform5 step05_S_grouped
    ring
  constructor
  · ring
  · unfold step05_noise_compact step05_noise_blocked
    ring

end V0010Cert
