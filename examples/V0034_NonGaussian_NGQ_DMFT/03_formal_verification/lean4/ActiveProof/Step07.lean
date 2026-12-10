import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step07_kernel_span_projection
    (a lam hw upi : Real)
    (k11 k12 k21 k22 cw1 cw2 v1 v2 : Real)
    (hstat : a + lam = 0)
    (hhu : hw + upi = 0)
    (hv1 : v1 = k11 * cw1 + k12 * cw2)
    (hv2 : v2 = k21 * cw1 + k22 * cw2) :
    And (lam = -a)
      (And ((1 / 2 : Real) * (a + lam) ^ 2 + (hw + upi) = 0)
        ((v1 - (k11 * cw1 + k12 * cw2)) ^ 2 +
         (v2 - (k21 * cw1 + k22 * cw2)) ^ 2 = 0)) := by
  constructor
  linarith
  constructor
  rw [hstat, hhu]
  ring
  rw [hv1, hv2]
  ring

end V0034Cert

end
