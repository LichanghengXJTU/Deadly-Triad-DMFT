import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step05_trace_Q_parameters
    (kc ka rho1 delta1 ratio1 rho2 delta2 ratio2 : ℝ) :
    let gw1 : ℝ := kc * rho1 * delta1
    let gw2 : ℝ := kc * rho2 * delta2
    let gpi1 : ℝ := ka * rho1 * delta1 * ratio1
    let gpi2 : ℝ := ka * rho2 * delta2 * ratio2
    let Qww : ℝ := (gw1 ^ 2 + gw2 ^ 2) / 2
    let Qpp : ℝ := (gpi1 ^ 2 + gpi2 ^ 2) / 2
    let Qwp : ℝ := (gw1 * gpi1 + gw2 * gpi2) / 2
    let Qsum : ℝ := Qww + 2 * Qwp + Qpp
    let TraceSquare : ℝ :=
      ((kc * rho1 * delta1 + ka * rho1 * delta1 * ratio1) ^ 2 +
        (kc * rho2 * delta2 + ka * rho2 * delta2 * ratio2) ^ 2) / 2
    Qsum = TraceSquare := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  dsimp only
  field_simp [h2]
  ring

end V0025Cert
