import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

private def step11_mm (n : ℕ) (A B : Mat) : Mat :=
  fun i j => sumN n (fun k => A i k * B k j)

private def step11_tp (A : Mat) : Mat := fun i j => A j i

private def step11_tr (n : ℕ) (A : Mat) : ℝ :=
  sumN n (fun i => A i i)

private def step11_cramerWeight (n : ℕ) (I : ℕ → ℝ) (R : ℕ) (q : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) * I q)) / sumN R (fun r => Real.exp (-((n : ℝ) * I r)))

private def step11_Tmax (R : ℕ) (I2 : ℝ) : ℝ :=
  Real.log (R : ℝ) / I2

private lemma step11_sumN_mul_sumN (n m : ℕ) (f g : ℕ → ℝ) :
    sumN n f * sumN m g = sumN n (fun i => sumN m (fun j => f i * g j)) := by
  rw [← sumN_scale_r n (sumN m g) f]
  apply sumN_ext
  intro i _
  exact (sumN_scale_l m (f i) g).symm

private lemma step11_L1 (N K : ℕ) (a : ℕ) (Kφ M1 Kψ M2 : Mat) :
    sumN K (fun c => (sumN N (fun b => Kφ a b * M1 b c)) *
                    (sumN K (fun d => M2 a d * Kψ c d)))
  = sumN N (fun b => sumN K (fun c => sumN K (fun d =>
        Kφ a b * M1 b c * Kψ c d * M2 a d))) := by
  have h1 : ∀ c, (sumN N (fun b => Kφ a b * M1 b c)) *
                (sumN K (fun d => M2 a d * Kψ c d))
              = sumN N (fun b => sumN K (fun d => (Kφ a b * M1 b c) * (M2 a d * Kψ c d))) :=
    fun c => step11_sumN_mul_sumN N K (fun b => Kφ a b * M1 b c) (fun d => M2 a d * Kψ c d)
  calc
    sumN K (fun c => (sumN N (fun b => Kφ a b * M1 b c)) *
                    (sumN K (fun d => M2 a d * Kψ c d)))
        = sumN K (fun c => sumN N (fun b => sumN K (fun d => (Kφ a b * M1 b c) * (M2 a d * Kψ c d)))) := by
            apply sumN_ext
            intro c _
            exact h1 c
    _ = sumN N (fun b => sumN K (fun c => sumN K (fun d => (Kφ a b * M1 b c) * (M2 a d * Kψ c d)))) :=
            sumN_comm K N (fun c b => sumN K (fun d => (Kφ a b * M1 b c) * (M2 a d * Kψ c d)))
    _ = sumN N (fun b => sumN K (fun c => sumN K (fun d =>
          Kφ a b * M1 b c * Kψ c d * M2 a d))) := by
            apply sumN_ext
            intro b _
            apply sumN_ext
            intro c _
            apply sumN_ext
            intro d _
            ring

private lemma step11_L2 (N K : ℕ) (a : ℕ) (Kφ M1 Kψ M2 : Mat) :
    sumN N (fun b => Kφ a b * sumN K (fun c =>
        (sumN K (fun d => M1 b d * Kψ d c)) * M2 a c))
  = sumN N (fun b => sumN K (fun c => sumN K (fun d =>
        Kφ a b * M1 b c * Kψ c d * M2 a d))) := by
  apply sumN_ext
  intro b _
  calc
    Kφ a b * sumN K (fun c => (sumN K (fun d => M1 b d * Kψ d c)) * M2 a c)
        = sumN K (fun c => Kφ a b * ((sumN K (fun d => M1 b d * Kψ d c)) * M2 a c)) :=
            (sumN_scale_l K (Kφ a b) (fun c => (sumN K (fun d => M1 b d * Kψ d c)) * M2 a c)).symm
    _ = sumN K (fun c => Kφ a b * sumN K (fun d => M1 b d * Kψ d c * M2 a c)) := by
            apply sumN_ext
            intro c _
            rw [sumN_scale_r K (M2 a c) (fun d => M1 b d * Kψ d c)]
    _ = sumN K (fun c => sumN K (fun d => Kφ a b * (M1 b d * Kψ d c * M2 a c))) := by
            apply sumN_ext
            intro c _
            exact (sumN_scale_l K (Kφ a b) (fun d => M1 b d * Kψ d c * M2 a c)).symm
    _ = sumN K (fun d => sumN K (fun c => Kφ a b * (M1 b d * Kψ d c * M2 a c))) :=
            sumN_comm K K (fun c d => Kφ a b * (M1 b d * Kψ d c * M2 a c))
    _ = sumN K (fun c => sumN K (fun d => Kφ a b * M1 b c * Kψ c d * M2 a d)) := by
            apply sumN_ext
            intro d _
            apply sumN_ext
            intro c _
            ring

private lemma step11_gram_iso (N K : ℕ) (Kφ M1 Kψ M2 : Mat) :
    step11_tr N (step11_mm K (step11_mm N Kφ M1) (step11_tp (step11_mm K M2 (step11_tp Kψ))))
  = step11_tr N (step11_mm N Kφ (step11_mm K (step11_mm K M1 Kψ) (step11_tp M2))) := by
  unfold step11_tr step11_mm step11_tp
  apply sumN_ext
  intro a _
  exact (step11_L1 N K a Kφ M1 Kψ M2).trans (step11_L2 N K a Kφ M1 Kψ M2).symm

private theorem step11_cramer_weight_sum (n R : ℕ) (I : ℕ → ℝ)
    (hZ : sumN R (fun r => Real.exp (-((n : ℝ) * I r))) ≠ 0) :
    sumN R (fun q => step11_cramerWeight n I R q) = 1 := by
  calc
    sumN R (fun q => step11_cramerWeight n I R q)
        = sumN R (fun q => Real.exp (-((n : ℝ) * I q)) *
                    (sumN R (fun r => Real.exp (-((n : ℝ) * I r))))⁻¹) := by
            apply sumN_ext
            intro q _
            unfold step11_cramerWeight
            rw [div_eq_mul_inv]
    _ = (sumN R (fun q => Real.exp (-((n : ℝ) * I q)))) *
          (sumN R (fun r => Real.exp (-((n : ℝ) * I r))))⁻¹ :=
            sumN_scale_r R ((sumN R (fun r => Real.exp (-((n : ℝ) * I r))))⁻¹)
              (fun q => Real.exp (-((n : ℝ) * I q)))
    _ = 1 := by
            exact div_self hZ

private theorem step11_Tmax_mul (R : ℕ) (I2 : ℝ) (hI2 : I2 ≠ 0) :
    I2 * step11_Tmax R I2 = Real.log (R : ℝ) := by
  unfold step11_Tmax
  field_simp [hI2] <;> ring

theorem v0025_ngq_step11_cramer_quenched_and_gram_isometry
    (N K n R : ℕ) (I : ℕ → ℝ) (Kφ M1 Kψ M2 : Mat) (I2 : ℝ)
    (hZ : sumN R (fun r => Real.exp (-((n : ℝ) * I r))) ≠ 0)
    (hI2 : I2 ≠ 0) :
    (sumN R (fun q => step11_cramerWeight n I R q) = 1) ∧
    (step11_tr N (step11_mm K (step11_mm N Kφ M1) (step11_tp (step11_mm K M2 (step11_tp Kψ))))
      = step11_tr N (step11_mm N Kφ (step11_mm K (step11_mm K M1 Kψ) (step11_tp M2)))) ∧
    (I2 * step11_Tmax R I2 = Real.log (R : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact step11_cramer_weight_sum n R I hZ
  · exact step11_gram_iso N K Kφ M1 Kψ M2
  · exact step11_Tmax_mul R I2 hI2

end V0025Cert
