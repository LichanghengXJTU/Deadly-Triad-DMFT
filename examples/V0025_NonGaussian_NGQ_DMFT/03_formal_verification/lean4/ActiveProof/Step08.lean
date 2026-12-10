import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step08_functional_measure_pushforward
    (kww kwp kpp xw xp : ℝ)
    (w1 w2 w3 p11 p12 p21 p22 p31 p32 : ℝ)
    (hdet : kww * kpp - kwp ^ 2 ≠ 0) :
    (xw * (((kpp / (kww * kpp - kwp ^ 2)) * xw) +
            (((-kwp) / (kww * kpp - kwp ^ 2)) * xp)) +
      xp * ((((-kwp) / (kww * kpp - kwp ^ 2)) * xw) +
            ((kww / (kww * kpp - kwp ^ 2)) * xp))
       = (kpp * xw ^ 2 - 2 * kwp * xw * xp + kww * xp ^ 2) /
            (kww * kpp - kwp ^ 2)) ∧
    (w1 * p11 + w2 * p21 + w3 * (1 - p31 - p32) +
       (w1 * p12 + w2 * p22 + w3 * p31) +
       (w1 * (1 - p11 - p12) + w2 * (1 - p21 - p22) + w3 * p32)
       = w1 + w2 + w3) := by
  constructor
  · field_simp [hdet]
    ring
  · ring

end V0025Cert
end
