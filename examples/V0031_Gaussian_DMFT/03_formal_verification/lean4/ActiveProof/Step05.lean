import DMFTFoundations

noncomputable section

namespace V0031Cert

open DMFTFoundations

theorem v0031_step05_grouped_order_parameters
    (B : ℕ) (piw : ℕ → ℝ)
    (kc ka epsf Gw Gpi Gmu Geta Dfield Tfield Jw Jp icurr : ℝ)
    (Hdd Hdt Htt UwD UwT UpD UpT : ℝ) :
    (sumN B (fun b => piw b * ((kc * Gw) * (ka * Gpi))) =
      sumN B (fun b => piw b * ((kc * ka) * (Gw * Gpi)))) ∧
    ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) ∧
    ((kc * Gw) * (epsf * Geta) = (kc * epsf) * (Gw * Geta)) ∧
    ((ka * Gpi) * (epsf * Geta) = (ka * epsf) * (Gpi * Geta)) ∧
    (((-1 : ℝ) / 2) *
        ((kc * Gw) ^ 2 + (ka * Gpi) ^ 2 + (0 * Gmu) ^ 2 + (epsf * Geta) ^ 2 +
          2 * (kc * Gw) * (ka * Gpi) + 2 * (kc * Gw) * (epsf * Geta) +
          2 * (ka * Gpi) * (epsf * Geta)) =
      ((-1 : ℝ) / 2) *
        (kc ^ 2 * Gw ^ 2 + ka ^ 2 * Gpi ^ 2 + epsf ^ 2 * Geta ^ 2 +
          2 * (kc * ka) * (Gw * Gpi) + 2 * (kc * epsf) * (Gw * Geta) +
          2 * (ka * epsf) * (Gpi * Geta))) ∧
    (((-1 : ℝ) / 2) *
        (Hdd * Dfield ^ 2 + (Hdt * Dfield * Tfield + Hdt * Dfield * Tfield) +
          Htt * Tfield ^ 2) =
      ((-1 : ℝ) / 2) *
        (Hdd * Dfield ^ 2 + 2 * Hdt * Dfield * Tfield + Htt * Tfield ^ 2)) ∧
    (icurr * (Jw * (UwD * Dfield + UwT * Tfield) +
        Jp * (UpD * Dfield + UpT * Tfield)) =
      icurr * (UwD * Jw * Dfield + UwT * Jw * Tfield +
        UpD * Jp * Dfield + UpT * Jp * Tfield)) := by
  constructor
  · apply sumN_ext
    intro b hb
    ring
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

end V0031Cert
