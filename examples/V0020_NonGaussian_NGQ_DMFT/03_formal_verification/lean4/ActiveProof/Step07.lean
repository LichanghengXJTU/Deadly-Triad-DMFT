import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

private def gram11 (k11 k12 k21 k22 : ℝ) : ℝ :=
  k11 * k11 + k21 * k21

private def gram12 (k11 k12 k21 k22 : ℝ) : ℝ :=
  k11 * k12 + k21 * k22

private def gram21 (k11 k12 k21 k22 : ℝ) : ℝ :=
  k12 * k11 + k22 * k21

private def gram22 (k11 k12 k21 k22 : ℝ) : ℝ :=
  k12 * k12 + k22 * k22

private def det2 (a b c d : ℝ) : ℝ :=
  a * d - b * c

private def gramDet (k11 k12 k21 k22 : ℝ) : ℝ :=
  det2 (gram11 k11 k12 k21 k22)
       (gram12 k11 k12 k21 k22)
       (gram21 k11 k12 k21 k22)
       (gram22 k11 k12 k21 k22)

private def rhs1 (k11 k12 k21 k22 v1 v2 : ℝ) : ℝ :=
  k11 * v1 + k21 * v2

private def rhs2 (k11 k12 k21 k22 v1 v2 : ℝ) : ℝ :=
  k12 * v1 + k22 * v2

private def cinv11 (k11 k12 k21 k22 : ℝ) : ℝ :=
  gram22 k11 k12 k21 k22 / gramDet k11 k12 k21 k22

private def cinv12 (k11 k12 k21 k22 : ℝ) : ℝ :=
  (-(gram12 k11 k12 k21 k22)) / gramDet k11 k12 k21 k22

private def cinv21 (k11 k12 k21 k22 : ℝ) : ℝ :=
  (-(gram21 k11 k12 k21 k22)) / gramDet k11 k12 k21 k22

private def cinv22 (k11 k12 k21 k22 : ℝ) : ℝ :=
  gram11 k11 k12 k21 k22 / gramDet k11 k12 k21 k22

private def cw1 (k11 k12 k21 k22 v1 v2 : ℝ) : ℝ :=
  cinv11 k11 k12 k21 k22 * rhs1 k11 k12 k21 k22 v1 v2 +
  cinv12 k11 k12 k21 k22 * rhs2 k11 k12 k21 k22 v1 v2

private def cw2 (k11 k12 k21 k22 v1 v2 : ℝ) : ℝ :=
  cinv21 k11 k12 k21 k22 * rhs1 k11 k12 k21 k22 v1 v2 +
  cinv22 k11 k12 k21 k22 * rhs2 k11 k12 k21 k22 v1 v2

private def pVw1 (k11 k12 k21 k22 v1 v2 : ℝ) : ℝ :=
  (k11 * cinv11 k11 k12 k21 k22 * k11 +
   k12 * cinv21 k11 k12 k21 k22 * k11 +
   k11 * cinv12 k11 k12 k21 k22 * k12 +
   k12 * cinv22 k11 k12 k21 k22 * k12) * v1 +
  (k11 * cinv11 k11 k12 k21 k22 * k21 +
   k12 * cinv21 k11 k12 k21 k22 * k21 +
   k11 * cinv12 k11 k12 k21 k22 * k22 +
   k12 * cinv22 k11 k12 k21 k22 * k22) * v2

private def pVw2 (k11 k12 k21 k22 v1 v2 : ℝ) : ℝ :=
  (k21 * cinv11 k11 k12 k21 k22 * k11 +
   k22 * cinv21 k11 k12 k21 k22 * k11 +
   k21 * cinv12 k11 k12 k21 k22 * k12 +
   k22 * cinv22 k11 k12 k21 k22 * k12) * v1 +
  (k21 * cinv11 k11 k12 k21 k22 * k21 +
   k22 * cinv21 k11 k12 k21 k22 * k21 +
   k21 * cinv12 k11 k12 k21 k22 * k22 +
   k22 * cinv22 k11 k12 k21 k22 * k22) * v2

theorem v0020_ngq_step07_kernel_span_projection
    (B Obar O k11 k12 k21 k22 v1 v2 : ℝ)
    (hdet : gramDet k11 k12 k21 k22 ≠ 0) :
    ((Obar - O) + (O - Obar) = (0 : ℝ)) ∧
    (O - Obar + Obar = O) ∧
    ((B / 2) * (0 : ℝ) ^ 2 = (0 : ℝ)) ∧
    (gram11 k11 k12 k21 k22 * cw1 k11 k12 k21 k22 v1 v2 +
        gram12 k11 k12 k21 k22 * cw2 k11 k12 k21 k22 v1 v2 =
        rhs1 k11 k12 k21 k22 v1 v2) ∧
    (gram21 k11 k12 k21 k22 * cw1 k11 k12 k21 k22 v1 v2 +
        gram22 k11 k12 k21 k22 * cw2 k11 k12 k21 k22 v1 v2 =
        rhs2 k11 k12 k21 k22 v1 v2) ∧
    (pVw1 k11 k12 k21 k22 v1 v2 =
        k11 * cw1 k11 k12 k21 k22 v1 v2 +
        k12 * cw2 k11 k12 k21 k22 v1 v2) ∧
    (pVw2 k11 k12 k21 k22 v1 v2 =
        k21 * cw1 k11 k12 k21 k22 v1 v2 +
        k22 * cw2 k11 k12 k21 k22 v1 v2) := by
  have hdet' :
      (k11 * k11 + k21 * k21) * (k12 * k12 + k22 * k22) -
        (k11 * k12 + k21 * k22) * (k12 * k11 + k22 * k21) ≠ 0 := by
    dsimp only [gramDet, det2, gram11, gram12, gram21, gram22]
    exact hdet
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · dsimp only [cw1, cw2, rhs1, rhs2, cinv11, cinv12, cinv21, cinv22,
       gram11, gram12, gram21, gram22, gramDet, det2]
    field_simp [hdet']
    ring
  · dsimp only [cw1, cw2, rhs1, rhs2, cinv11, cinv12, cinv21, cinv22,
       gram11, gram12, gram21, gram22, gramDet, det2]
    field_simp [hdet']
    ring
  · dsimp only [pVw1, cw1, cw2, rhs1, rhs2, cinv11, cinv12, cinv21, cinv22,
       gram11, gram12, gram21, gram22, gramDet, det2]
    field_simp [hdet']
    ring
  · dsimp only [pVw2, cw1, cw2, rhs1, rhs2, cinv11, cinv12, cinv21, cinv22,
       gram11, gram12, gram21, gram22, gramDet, det2]
    field_simp [hdet']
    ring

end V0020Cert
