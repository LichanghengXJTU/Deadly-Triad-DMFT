import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

private def step07_matVec2 (k11 k12 k21 k22 c1 c2 : ℝ) : ℝ × ℝ :=
  (k11 * c1 + k12 * c2, k21 * c1 + k22 * c2)

private def step07_colComb2 (k11 k12 k21 k22 c1 c2 : ℝ) : ℝ × ℝ :=
  (c1 * k11 + c2 * k12, c1 * k21 + c2 * k22)

theorem v0032_ngq_step07_kernel_span_projection
    (k11 k12 k21 k22 c1 c2 : ℝ) :
    step07_colComb2 k11 k12 k21 k22 c1 c2 =
      step07_matVec2 k11 k12 k21 k22 c1 c2 := by
  unfold step07_colComb2 step07_matVec2
  apply Prod.ext
  · ring
  · ring

end V0032Cert

end
