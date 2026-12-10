import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

private def cramerDenom (R : ℕ) (n : ℝ) (I : ℝ → ℝ) (v : ℕ → ℝ) : ℝ :=
  sumN R (fun r => Real.exp (-(n * I (v r))))

private def cramerWeight (R : ℕ) (n : ℝ) (I : ℝ → ℝ) (v : ℕ → ℝ) (q : ℕ) : ℝ :=
  Real.exp (-(n * I (v q))) / cramerDenom R n I v

private def cramerSum (R : ℕ) (n : ℝ) (I : ℝ → ℝ) (v : ℕ → ℝ) : ℝ :=
  sumN R (fun q => cramerWeight R n I v q)

private def tmaxHorizon (R : ℕ) (iv : ℝ) : ℝ :=
  Real.log (R : ℝ) / iv

private def gramLeft2 (kh1 kh2 ks1 ks2 : ℝ) (M1 M2 : Mat) : ℝ :=
  (kh1 * M1 0 0 * ks1) * (kh1 * M2 0 0 * ks1) +
  (kh1 * M1 0 1 * ks2) * (kh1 * M2 0 1 * ks2) +
  (kh2 * M1 1 0 * ks1) * (kh2 * M2 1 0 * ks1) +
  (kh2 * M1 1 1 * ks2) * (kh2 * M2 1 1 * ks2)

private def gramRight2 (kh1 kh2 ks1 ks2 : ℝ) (M1 M2 : Mat) : ℝ :=
  kh1 ^ 2 * M1 0 0 * ks1 ^ 2 * M2 0 0 +
  kh1 ^ 2 * M1 0 1 * ks2 ^ 2 * M2 0 1 +
  kh2 ^ 2 * M1 1 0 * ks1 ^ 2 * M2 1 0 +
  kh2 ^ 2 * M1 1 1 * ks2 ^ 2 * M2 1 1

theorem v0020_ngq_step11_cramer_quenched_and_gram_isometry
    (R : ℕ) (n : ℝ) (I : ℝ → ℝ) (v : ℕ → ℝ)
    (hS : cramerDenom R n I v ≠ 0)
    (hI2 : I (v 2) ≠ 0)
    (kh1 kh2 ks1 ks2 : ℝ) (M1 M2 : Mat) :
    (cramerSum R n I v = 1) ∧
    ((tmaxHorizon R (I (v 2)) * I (v 2) = Real.log (R : ℝ)) ∧
     (gramLeft2 kh1 kh2 ks1 ks2 M1 M2 =
      gramRight2 kh1 kh2 ks1 ks2 M1 M2)) := by
  constructor
  · let d : ℝ := cramerDenom R n I v
    have hd : d ≠ 0 := by
      simpa [d] using hS
    calc
      cramerSum R n I v = sumN R (fun q => Real.exp (-(n * I (v q))) / d) := by
        unfold cramerSum cramerWeight
        rfl
      _ = sumN R (fun q => Real.exp (-(n * I (v q))) * d⁻¹) := by
        apply sumN_ext
        intro q _
        rw [div_eq_mul_inv]
      _ = sumN R (fun q => Real.exp (-(n * I (v q)))) * d⁻¹ := by
        rw [sumN_scale_r R d⁻¹ (fun q => Real.exp (-(n * I (v q))))]
      _ = d * d⁻¹ := by
        rfl
      _ = 1 := by
        exact mul_inv_cancel₀ hd
  · constructor
    · unfold tmaxHorizon
      field_simp [hI2]
    · unfold gramLeft2 gramRight2
      ring

end V0020Cert
