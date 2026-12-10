import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

theorem v0035_ngq_step05_trace_Q_parameters
    (h1 h2 p1 p2 m1 m2 kc ka : ℝ) :
    (kc ^ 2 * (h1 + h2) ^ 2 +
      ka ^ 2 * (p1 + p2) ^ 2 +
      kc * ka * (h1 + h2) * (p1 + p2) +
      ka ^ 2 * (m1 + m2) ^ 2 +
      ka ^ 2 * (p1 + p2) * (m1 + m2) +
      kc * ka * (h1 + h2) * (m1 + m2))
    =
    (kc * kc * (h1 ^ 2 + 2 * h1 * h2 + h2 ^ 2) +
      ka * ka * (p1 ^ 2 + 2 * p1 * p2 + p2 ^ 2) +
      kc * ka * (h1 * p1 + h1 * p2 + h2 * p1 + h2 * p2) +
      ka * ka * (m1 ^ 2 + 2 * m1 * m2 + m2 ^ 2) +
      ka * ka * (p1 * m1 + p1 * m2 + p2 * m1 + p2 * m2) +
      kc * ka * (h1 * m1 + h1 * m2 + h2 * m1 + h2 * m2)) := by
  ring

end V0035Cert
