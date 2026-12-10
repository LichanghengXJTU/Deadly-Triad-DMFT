import DMFTFoundations

noncomputable section

namespace V0024Cert

open DMFTFoundations

theorem v0024_step05_grouped_order_parameters
    (n : ℕ)
    (S_kin : ℕ → ℝ)
    (HDD HDt Htt : ℕ → ℝ)
    (D1 Dt : ℕ → ℝ)
    (UwD Uwt UpiD Upit UmuD Umut : ℕ → ℝ)
    (Xw Xpi Xmu : ℕ → ℝ)
    (Qww Qwp Qwmu Qpp Qpimu Qmumu : ℕ → ℝ)
    (kc ka : ℝ) (Gw Gpi : ℝ)
    (Qww0 Qwp0 Qpp0 : ℝ) :
    (sumN n (fun i =>
      S_kin i - ((1 : ℝ) / 2) *
        (HDD i * (D1 i) ^ 2 + 2 * (HDt i) * (D1 i) * (Dt i) + Htt i * (Dt i) ^ 2
         - 2 * (UwD i * (Xw i) * (D1 i) + Uwt i * (Xw i) * (Dt i)
                + UpiD i * (Xpi i) * (D1 i) + Upit i * (Xpi i) * (Dt i)
                + UmuD i * (Xmu i) * (D1 i) + Umut i * (Xmu i) * (Dt i))
         + (Qww i * (Xw i) ^ 2 + 2 * (Qwp i) * (Xw i) * (Xpi i)
            + 2 * (Qwmu i) * (Xw i) * (Xmu i) + Qpp i * (Xpi i) ^ 2
            + 2 * (Qpimu i) * (Xpi i) * (Xmu i) + Qmumu i * (Xmu i) ^ 2)))
    =
    sumN n (fun i =>
      S_kin i - ((1 : ℝ) / 2) *
        (HDD i * (D1 i) ^ 2 + 2 * (HDt i) * (D1 i) * (Dt i) + Htt i * (Dt i) ^ 2
         + Qww i * (Xw i) ^ 2 + 2 * (Qwp i) * (Xw i) * (Xpi i)
         + 2 * (Qwmu i) * (Xw i) * (Xmu i) + Qpp i * (Xpi i) ^ 2
         + 2 * (Qpimu i) * (Xpi i) * (Xmu i) + Qmumu i * (Xmu i) ^ 2
         - 2 * (UwD i * (Xw i) * (D1 i)) - 2 * (Uwt i * (Xw i) * (Dt i))
         - 2 * (UpiD i * (Xpi i) * (D1 i)) - 2 * (Upit i * (Xpi i) * (Dt i))
         - 2 * (UmuD i * (Xmu i) * (D1 i)) - 2 * (Umut i * (Xmu i) * (Dt i)))))
    ∧
    ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi) ∧
     ((kc ^ 2) * (Qww0 * Gw ^ 2) + (kc * ka) * (2 * Qwp0 * Gw * Gpi)
        + (ka ^ 2) * (Qpp0 * Gpi ^ 2)
      =
      Qww0 * (kc * Gw) ^ 2 + 2 * Qwp0 * ((kc * Gw) * (ka * Gpi))
        + Qpp0 * (ka * Gpi) ^ 2)) := by
  constructor
  · apply sumN_ext
    intro i hi
    ring
  · constructor
    · ring
    · ring

end V0024Cert
