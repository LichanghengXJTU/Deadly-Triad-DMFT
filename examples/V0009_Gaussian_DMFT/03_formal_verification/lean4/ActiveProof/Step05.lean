import DMFTFoundations

noncomputable section

namespace V0009Cert

open DMFTFoundations

theorem v0009_step05_grouped_order_parameters
    (kc ka Gw Gpi D1 T1 Fw Fp Fm Kwp Kwm Kpm W P M What Phat Mhat : ℝ) :
    ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) ∧
    ((-1 / 2) * (
        (D1 * W - Fw * What) ^ 2
        + (-T1 * (P - M) - Fp * Phat) ^ 2
        + (-Fm * Mhat) ^ 2
        + 2 * Kwp * (D1 * W - Fw * What) * (-T1 * (P - M) - Fp * Phat)
        + 2 * Kwm * (D1 * W - Fw * What) * (-Fm * Mhat)
        + 2 * Kpm * (-T1 * (P - M) - Fp * Phat) * (-Fm * Mhat))
      = (-1 / 2) * (
        (D1 ^ 2) * W ^ 2
        + (-2 * Kwp * D1 * T1) * W * (P - M)
        + (T1 ^ 2) * (P - M) ^ 2
        + (-2 * D1 * Fw) * W * What
        + (2 * Kwp * Fw * T1) * What * (P - M)
        + (-2 * Kwp * D1 * Fp) * W * Phat
        + (2 * T1 * Fp) * (P - M) * Phat
        + (-2 * Kwm * D1 * Fm) * W * Mhat
        + (2 * Kpm * T1 * Fm) * (P - M) * Mhat
        + (Fw ^ 2) * What ^ 2
        + (Fp ^ 2) * Phat ^ 2
        + (Fm ^ 2) * Mhat ^ 2
        + (2 * Kwp * Fw * Fp) * What * Phat
        + (2 * Kwm * Fw * Fm) * What * Mhat
        + (2 * Kpm * Fp * Fm) * Phat * Mhat))
  := by
    constructor
    · ring
    · ring

end V0009Cert
