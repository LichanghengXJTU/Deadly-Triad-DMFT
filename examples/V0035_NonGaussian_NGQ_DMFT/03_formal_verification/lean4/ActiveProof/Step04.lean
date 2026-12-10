import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

theorem v0035_ngq_step04_trace_36_term_expansion
    (x : Vec) (K : Mat) :
    (1 / 2 : ℝ) *
      (x 0 * (K 0 0 * x 0 + K 0 1 * x 1 + K 0 2 * x 2 + K 0 3 * x 3 + K 0 4 * x 4 + K 0 5 * x 5)
       + x 1 * (K 1 0 * x 0 + K 1 1 * x 1 + K 1 2 * x 2 + K 1 3 * x 3 + K 1 4 * x 4 + K 1 5 * x 5)
       + x 2 * (K 2 0 * x 0 + K 2 1 * x 1 + K 2 2 * x 2 + K 2 3 * x 3 + K 2 4 * x 4 + K 2 5 * x 5)
       + x 3 * (K 3 0 * x 0 + K 3 1 * x 1 + K 3 2 * x 2 + K 3 3 * x 3 + K 3 4 * x 4 + K 3 5 * x 5)
       + x 4 * (K 4 0 * x 0 + K 4 1 * x 1 + K 4 2 * x 2 + K 4 3 * x 3 + K 4 4 * x 4 + K 4 5 * x 5)
       + x 5 * (K 5 0 * x 0 + K 5 1 * x 1 + K 5 2 * x 2 + K 5 3 * x 3 + K 5 4 * x 4 + K 5 5 * x 5)) =
    (1 / 2 : ℝ) *
      (x 0 * K 0 0 * x 0 + x 0 * K 0 1 * x 1 + x 0 * K 0 2 * x 2
       + x 0 * K 0 3 * x 3 + x 0 * K 0 4 * x 4 + x 0 * K 0 5 * x 5
       + x 1 * K 1 0 * x 0 + x 1 * K 1 1 * x 1 + x 1 * K 1 2 * x 2
       + x 1 * K 1 3 * x 3 + x 1 * K 1 4 * x 4 + x 1 * K 1 5 * x 5
       + x 2 * K 2 0 * x 0 + x 2 * K 2 1 * x 1 + x 2 * K 2 2 * x 2
       + x 2 * K 2 3 * x 3 + x 2 * K 2 4 * x 4 + x 2 * K 2 5 * x 5
       + x 3 * K 3 0 * x 0 + x 3 * K 3 1 * x 1 + x 3 * K 3 2 * x 2
       + x 3 * K 3 3 * x 3 + x 3 * K 3 4 * x 4 + x 3 * K 3 5 * x 5
       + x 4 * K 4 0 * x 0 + x 4 * K 4 1 * x 1 + x 4 * K 4 2 * x 2
       + x 4 * K 4 3 * x 3 + x 4 * K 4 4 * x 4 + x 4 * K 4 5 * x 5
       + x 5 * K 5 0 * x 0 + x 5 * K 5 1 * x 1 + x 5 * K 5 2 * x 2
       + x 5 * K 5 3 * x 3 + x 5 * K 5 4 * x 4 + x 5 * K 5 5 * x 5) := by
  ring

end V0035Cert

end
