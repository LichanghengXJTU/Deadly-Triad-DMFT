import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

def step04_dot6 (u v : Vec) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5

def step04_matVec6 (K : Mat) (v : Vec) : Vec :=
  fun i =>
    K i 0 * v 0 + K i 1 * v 1 + K i 2 * v 2 +
    K i 3 * v 3 + K i 4 * v 4 + K i 5 * v 5

theorem v0032_ngq_step04_trace_36_term_expansion
    (skin : ℝ) (K : Mat) (J : Vec) :
    skin + (1 / 2) * step04_dot6 J (step04_matVec6 K J) =
      skin + (1 / 2) *
        (J 0 * (K 0 0 * J 0 + K 0 1 * J 1 + K 0 2 * J 2 + K 0 3 * J 3 + K 0 4 * J 4 + K 0 5 * J 5)
       + J 1 * (K 1 0 * J 0 + K 1 1 * J 1 + K 1 2 * J 2 + K 1 3 * J 3 + K 1 4 * J 4 + K 1 5 * J 5)
       + J 2 * (K 2 0 * J 0 + K 2 1 * J 1 + K 2 2 * J 2 + K 2 3 * J 3 + K 2 4 * J 4 + K 2 5 * J 5)
       + J 3 * (K 3 0 * J 0 + K 3 1 * J 1 + K 3 2 * J 2 + K 3 3 * J 3 + K 3 4 * J 4 + K 3 5 * J 5)
       + J 4 * (K 4 0 * J 0 + K 4 1 * J 1 + K 4 2 * J 2 + K 4 3 * J 3 + K 4 4 * J 4 + K 4 5 * J 5)
       + J 5 * (K 5 0 * J 0 + K 5 1 * J 1 + K 5 2 * J 2 + K 5 3 * J 3 + K 5 4 * J 4 + K 5 5 * J 5)) := by
  rfl

end V0032Cert

end
