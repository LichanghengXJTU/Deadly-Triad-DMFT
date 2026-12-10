import DMFTFoundations

noncomputable section

namespace V0014Cert

open DMFTFoundations

theorem v0014_step05_grouped_order_parameters
    (kc ka kmu keta : ℝ)
    (yw yp d1 d2 t1 t2 gw1 gw2 gp1 gp2 gm1 gm2 ge1 ge2 Wvar Pvar Evar : ℝ)
    (Gw Gpi : ℝ) :
    ( (- (1 / 2)) *
        (((yw * d1 + yp * t1 + gw1 * Wvar + gp1 * Pvar + ge1 * Evar) ^ 2) +
         ((yw * d2 + yp * t2 + gw2 * Wvar + gp2 * Pvar + ge2 * Evar) ^ 2))
      =
      (- (1 / 2)) *
        ((d1 ^ 2 + d2 ^ 2) * yw ^ 2 +
         2 * (d1 * t1 + d2 * t2) * yw * yp +
         (t1 ^ 2 + t2 ^ 2) * yp ^ 2 +
         2 * (d1 * gw1 + d2 * gw2) * yw * Wvar +
         2 * (d1 * gp1 + d2 * gp2) * yw * Pvar +
         2 * (d1 * ge1 + d2 * ge2) * yw * Evar +
         2 * (t1 * gw1 + t2 * gw2) * yp * Wvar +
         2 * (t1 * gp1 + t2 * gp2) * yp * Pvar +
         2 * (t1 * ge1 + t2 * ge2) * yp * Evar +
         (gw1 ^ 2 + gw2 ^ 2) * Wvar ^ 2 +
         2 * (gw1 * gp1 + gw2 * gp2) * Wvar * Pvar +
         2 * (gw1 * ge1 + gw2 * ge2) * Wvar * Evar +
         (gp1 ^ 2 + gp2 ^ 2) * Pvar ^ 2 +
         2 * (gp1 * ge1 + gp2 * ge2) * Pvar * Evar +
         (ge1 ^ 2 + ge2 ^ 2) * Evar ^ 2) )
    ∧ ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi))
    ∧ (((kc * gw1) * (kc * gw1) + (kc * gw2) * (kc * gw2))
        = kc ^ 2 * (gw1 * gw1 + gw2 * gw2))
    ∧ (((kc * gw1) * (ka * gp1) + (kc * gw2) * (ka * gp2))
        = (kc * ka) * (gw1 * gp1 + gw2 * gp2))
    ∧ (((ka * gp1) * (ka * gp1) + (ka * gp2) * (ka * gp2))
        = ka ^ 2 * (gp1 * gp1 + gp2 * gp2))
    ∧ (((kmu * gm1) * (kmu * gm1) + (kmu * gm2) * (kmu * gm2))
        = kmu ^ 2 * (gm1 * gm1 + gm2 * gm2))
    ∧ (((keta * ge1) * (keta * ge1) + (keta * ge2) * (keta * ge2))
        = keta ^ 2 * (ge1 * ge1 + ge2 * ge2)) := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

end V0014Cert
