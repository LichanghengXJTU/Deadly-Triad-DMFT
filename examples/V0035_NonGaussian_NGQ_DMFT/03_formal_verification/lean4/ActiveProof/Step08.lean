import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

private def v0035_det2 (a b d : ℝ) : ℝ := a * d - b * b

private def v0035_inv11 (a b d : ℝ) : ℝ := d / v0035_det2 a b d

private def v0035_inv12 (a b d : ℝ) : ℝ := (-b) / v0035_det2 a b d

private def v0035_inv22 (a b d : ℝ) : ℝ := a / v0035_det2 a b d

private def v0035_quadInv (a b d x y : ℝ) : ℝ :=
  x * (v0035_inv11 a b d * x + v0035_inv12 a b d * y) +
  y * (v0035_inv12 a b d * x + v0035_inv22 a b d * y)

private def v0035_quadFrac (a b d x y : ℝ) : ℝ :=
  (d * x ^ 2 - 2 * b * x * y + a * y ^ 2) / v0035_det2 a b d

private def v0035_newWeight1 (t12 t22 w1 w2 : ℝ) : ℝ :=
  (1 - t12) * w1 + (1 - t22) * w2

private def v0035_newWeight2 (t12 t22 w1 w2 : ℝ) : ℝ :=
  t12 * w1 + t22 * w2

theorem v0035_ngq_step08_functional_measure_pushforward
    (a b d x y w1 w2 t12 t22 : ℝ)
    (hdet : a * d - b * b ≠ 0) :
    (v0035_quadInv a b d x y,
      v0035_newWeight1 t12 t22 w1 w2 + v0035_newWeight2 t12 t22 w1 w2) =
    (v0035_quadFrac a b d x y, w1 + w2) := by
  apply Prod.ext
  · unfold v0035_quadInv v0035_quadFrac v0035_inv11 v0035_inv12 v0035_inv22 v0035_det2
    field_simp [hdet]
    ring
  · unfold v0035_newWeight1 v0035_newWeight2
    ring

end V0035Cert
