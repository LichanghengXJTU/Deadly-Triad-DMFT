import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step11_cramer_quenched_and_gram_isometry
    (lam c1 c2 c3 : ℝ)
    (Kphi Kpsi M1 M2 : Matrix (Fin 2) (Fin 2) ℝ) :
    (Real.exp (lam * c1) /
          (Real.exp (lam * c1) + Real.exp (lam * c2) + Real.exp (lam * c3)) +
        Real.exp (lam * c2) /
          (Real.exp (lam * c1) + Real.exp (lam * c2) + Real.exp (lam * c3)) +
        Real.exp (lam * c3) /
          (Real.exp (lam * c1) + Real.exp (lam * c2) + Real.exp (lam * c3)) = 1) ∧
      Matrix.trace ((Kphi * M1) * Matrix.transpose (M2 * Matrix.transpose Kpsi)) =
        Matrix.trace (((Kphi * M1) * Kpsi) * Matrix.transpose M2) := by
  constructor
  · have hden_pos :
        0 < Real.exp (lam * c1) + Real.exp (lam * c2) + Real.exp (lam * c3) := by
      positivity
    have hden :
        Real.exp (lam * c1) + Real.exp (lam * c2) + Real.exp (lam * c3) ≠ 0 :=
      ne_of_gt hden_pos
    field_simp [hden]
  · simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

end V0033Cert
