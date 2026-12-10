import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

private def step07_entry (a b c d : ℝ) : Mat :=
  fun i j =>
    if i = 0 then
      if j = 0 then a else if j = 1 then b else 0
    else if i = 1 then
      if j = 0 then c else if j = 1 then d else 0
    else 0

private def step07_vec (u v : ℝ) : Vec :=
  fun j => if j = 0 then u else if j = 1 then v else 0

private def step07_mul2 (K : Mat) (v : Vec) : Vec :=
  fun i => K i 0 * v 0 + K i 1 * v 1

theorem v0036_ngq_step07_kernel_span_projection
    (a b c d u v : ℝ) :
    step07_mul2 (step07_entry a b c d) (step07_vec u v)
      = step07_vec (a * u + b * v) (c * u + d * v) := by
  funext i
  by_cases h0 : i = 0
  · rw [h0]
    simp [step07_mul2, step07_entry, step07_vec]
  · by_cases h1 : i = 1
    · rw [h1]
      simp [step07_mul2, step07_entry, step07_vec]
    · simp [step07_mul2, step07_entry, step07_vec, h0, h1]

end V0036Cert
