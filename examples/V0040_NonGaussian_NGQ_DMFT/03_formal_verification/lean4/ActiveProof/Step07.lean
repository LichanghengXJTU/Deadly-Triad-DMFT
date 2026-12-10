import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

private def step07_mul2 (A B : Mat) : Mat :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

private def step07_kphi (k11 k12 k21 k22 : ℝ) : Mat :=
  fun i j =>
    if i = 0 then
      if j = 0 then k11 else if j = 1 then k12 else 0
    else if i = 1 then
      if j = 0 then k21 else if j = 1 then k22 else 0
    else 0

private def step07_cw (cw11 cw12 cw21 cw22 : ℝ) : Mat :=
  fun i j =>
    if i = 0 then
      if j = 0 then cw11 else if j = 1 then cw12 else 0
    else if i = 1 then
      if j = 0 then cw21 else if j = 1 then cw22 else 0
    else 0

private def step07_vw (k11 k12 k21 k22 cw11 cw12 cw21 cw22 : ℝ) : Mat :=
  fun i j =>
    if i = 0 then
      if j = 0 then k11 * cw11 + k12 * cw21
      else if j = 1 then k11 * cw12 + k12 * cw22
      else 0
    else if i = 1 then
      if j = 0 then k21 * cw11 + k22 * cw21
      else if j = 1 then k21 * cw12 + k22 * cw22
      else 0
    else 0

theorem v0040_ngq_step07_kernel_span_projection
    (k11 k12 k21 k22 cw11 cw12 cw21 cw22 : ℝ) :
    step07_mul2 (step07_kphi k11 k12 k21 k22)
        (step07_cw cw11 cw12 cw21 cw22)
      = step07_vw k11 k12 k21 k22 cw11 cw12 cw21 cw22 := by
  funext i j
  unfold step07_mul2 step07_kphi step07_cw step07_vw
  by_cases hi0 : i = 0
  · by_cases hj0 : j = 0
    · simp [hi0, hj0]
    · by_cases hj1 : j = 1
      · simp [hi0, hj0, hj1]
      · simp [hi0, hj0, hj1]
  · by_cases hi1 : i = 1
    · by_cases hj0 : j = 0
      · simp [hi0, hi1, hj0]
      · by_cases hj1 : j = 1
        · simp [hi0, hi1, hj0, hj1]
        · simp [hi0, hi1, hj0, hj1]
    · simp [hi0, hi1]

end V0040Cert
