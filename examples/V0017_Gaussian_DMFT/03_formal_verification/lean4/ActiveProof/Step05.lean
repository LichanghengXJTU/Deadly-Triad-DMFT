import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

def step05SCompactCore
    (K11 K12 K13 K22 K23 K33 Fw Fp Fmu W P Mhat hD hT w z : ℝ) : ℝ :=
  K11 * (-Fw * W + hD * w) ^ 2
    + 2 * K12 * (-Fw * W + hD * w) * (-Fp * P + hT * z)
    + 2 * K13 * (-Fw * W + hD * w) * (-Fmu * Mhat)
    + K22 * (-Fp * P + hT * z) ^ 2
    + 2 * K23 * (-Fp * P + hT * z) * (-Fmu * Mhat)
    + K33 * (-Fmu * Mhat) ^ 2

def step05SGroupedCore
    (K11 K12 K13 K22 K23 K33 Fw Fp Fmu W P Mhat hD hT w z : ℝ) : ℝ :=
  K11 * Fw ^ 2 * W ^ 2
    + K22 * Fp ^ 2 * P ^ 2
    + K33 * Fmu ^ 2 * Mhat ^ 2
    + 2 * (K12 * Fw * Fp) * W * P
    + 2 * (K13 * Fw * Fmu) * W * Mhat
    + 2 * (K23 * Fp * Fmu) * P * Mhat
    + 2 * (-K11 * Fw * hD) * W * w
    + 2 * (-K12 * Fw * hT) * W * z
    + 2 * (-K12 * hD * Fp) * P * w
    + 2 * (-K22 * Fp * hT) * P * z
    + 2 * (-K13 * hD * Fmu) * Mhat * w
    + 2 * (-K23 * hT * Fmu) * Mhat * z
    + K11 * hD ^ 2 * w ^ 2
    + 2 * (K12 * hD * hT) * w * z
    + K22 * hT ^ 2 * z ^ 2

theorem v0017_step05_grouped_order_parameters
    (K11 K12 K13 K22 K23 K33 Fw Fp Fmu W P Mhat hD hT w z kc ka Gw Gpi : ℝ) :
    (-(1 / 2 : ℝ)) * step05SCompactCore K11 K12 K13 K22 K23 K33 Fw Fp Fmu W P Mhat hD hT w z
      = (-(1 / 2 : ℝ)) * step05SGroupedCore K11 K12 K13 K22 K23 K33 Fw Fp Fmu W P Mhat hD hT w z ∧
    (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi) := by
  constructor
  · have hcore :
        step05SCompactCore K11 K12 K13 K22 K23 K33 Fw Fp Fmu W P Mhat hD hT w z
          = step05SGroupedCore K11 K12 K13 K22 K23 K33 Fw Fp Fmu W P Mhat hD hT w z := by
      unfold step05SCompactCore step05SGroupedCore
      ring
    exact congrArg (fun x : ℝ => (-(1 / 2 : ℝ)) * x) hcore
  · ring

end V0017Cert
