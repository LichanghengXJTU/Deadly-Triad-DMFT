import DMFTFoundations

noncomputable section

namespace V0050Cert

open DMFTFoundations

theorem v0050_ngq_step05_trace_Q_parameters
    (N M B : ℕ) (hB : 0 < B) (hN : 0 < N) (hM : 0 < M)
    (kc ka cw cp : Vec) :
    sumN B (fun b =>
        ((kc b * cw b) / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((kc b * cw b) / ((B : ℝ) * Real.sqrt (N : ℝ)))
      + ((ka b * cp b) / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((ka b * cp b) / ((B : ℝ) * Real.sqrt (M : ℝ)))
      + ((kc b * cw b) / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((ka b * cp b) / ((B : ℝ) * Real.sqrt (M : ℝ))))
    =
    sumN B (fun b =>
        ((kc b) ^ 2 * (cw b) ^ 2) / ((B : ℝ) ^ 2 * (N : ℝ))
      + ((ka b) ^ 2 * (cp b) ^ 2) / ((B : ℝ) ^ 2 * (M : ℝ))
      + ((kc b) * (ka b) * (cw b) * (cp b)) /
          ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ))) := by
  apply sumN_ext B
  intro b hb
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hsMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hBsN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsNne
  have hBsM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsMne
  have hDww : (B : ℝ) ^ 2 * (N : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hBne) (ne_of_gt hNpos)
  have hDpp : (B : ℝ) ^ 2 * (M : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hBne) (ne_of_gt hMpos)
  have hDwp : (B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hBne) hsNne) hsMne
  have hNsqrt_mul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hNpos)
  have hMsqrt_mul : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hMpos)
  have h1 : ((kc b * cw b) / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((kc b * cw b) / ((B : ℝ) * Real.sqrt (N : ℝ)))
        = ((kc b) ^ 2 * (cw b) ^ 2) / ((B : ℝ) ^ 2 * (N : ℝ)) := by
    field_simp [hBsN, hDww]
    rw [show (B : ℝ) * Real.sqrt (N : ℝ) * ((B : ℝ) * Real.sqrt (N : ℝ)) =
        (B : ℝ) ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) by ring]
    rw [hNsqrt_mul]
    ring
  have h2 : ((ka b * cp b) / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((ka b * cp b) / ((B : ℝ) * Real.sqrt (M : ℝ)))
        = ((ka b) ^ 2 * (cp b) ^ 2) / ((B : ℝ) ^ 2 * (M : ℝ)) := by
    field_simp [hBsM, hDpp]
    rw [show (B : ℝ) * Real.sqrt (M : ℝ) * ((B : ℝ) * Real.sqrt (M : ℝ)) =
        (B : ℝ) ^ 2 * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) by ring]
    rw [hMsqrt_mul]
    ring
  have h3 : ((kc b * cw b) / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((ka b * cp b) / ((B : ℝ) * Real.sqrt (M : ℝ)))
        = ((kc b) * (ka b) * (cw b) * (cp b)) /
            ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ)) := by
    field_simp [hBsN, hBsM, hDwp]
    ring
  rw [h1, h2, h3]

end V0050Cert
