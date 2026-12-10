import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

private def matMul (n k m : ℕ) (A B : Mat) : Mat :=
  fun i j => sumN k (fun t => A i t * B t j)

private def matTrans (A : Mat) : Mat :=
  fun i j => A j i

private def matTrace (n : ℕ) (A : Mat) : ℝ :=
  sumN n (fun i => A i i)

private theorem v0034_step11_matMul_assoc (n m k l : ℕ) (A B C : Mat) :
    matMul n k l (matMul n m k A B) C =
    matMul n m l A (matMul m k l B C) := by
  funext i j
  simp only [matMul]
  calc
    sumN k (fun t => sumN m (fun s => A i s * B s t) * C t j)
        = sumN k (fun t => sumN m (fun s => (A i s * B s t) * C t j)) := by
            apply sumN_ext
            intro t ht
            rw [sumN_scale_r m (C t j) (fun s => A i s * B s t)]
    _ = sumN m (fun s => sumN k (fun t => (A i s * B s t) * C t j)) := by
            rw [sumN_comm k m (fun t s => (A i s * B s t) * C t j)]
    _ = sumN m (fun s => sumN k (fun t => A i s * (B s t * C t j))) := by
            apply sumN_ext
            intro s hs
            apply sumN_ext
            intro t ht
            ring
    _ = sumN m (fun s => A i s * sumN k (fun t => B s t * C t j)) := by
            apply sumN_ext
            intro s hs
            rw [sumN_scale_l k (A i s) (fun t => B s t * C t j)]

theorem v0034_ngq_step11_cramer_quenched_and_gram_isometry
    (R : ℕ) (I : ℕ → ℝ)
    (hS : sumN R (fun q => Real.exp (-(R:ℝ) * I q)) ≠ 0)
    (Kφ M1 Kψ M2 : Mat) :
    (sumN R (fun q => Real.exp (-(R:ℝ) * I q) / sumN R (fun r => Real.exp (-(R:ℝ) * I r))) = 1) ∧
    (matTrace 2 (matMul 2 3 2 (matMul 2 3 3 (matMul 2 2 3 Kφ M1) Kψ) (matTrans M2)) =
     matTrace 2 (matMul 2 2 2 Kφ (matMul 2 3 2 M1 (matMul 3 3 2 Kψ (matTrans M2))))) := by
  constructor
  · let S := sumN R (fun r => Real.exp (-(R:ℝ) * I r))
    have hS' : S ≠ 0 := by simpa [S] using hS
    change sumN R (fun q => Real.exp (-(R:ℝ) * I q) / S) = 1
    have h1 : sumN R (fun q => Real.exp (-(R:ℝ) * I q) / S) =
              sumN R (fun q => Real.exp (-(R:ℝ) * I q) * S⁻¹) := by
      apply sumN_ext
      intro q hq
      rfl
    rw [h1, sumN_scale_r R S⁻¹ (fun q => Real.exp (-(R:ℝ) * I q))]
    rw [show sumN R (fun q => Real.exp (-(R:ℝ) * I q)) = S from rfl]
    change S / S = 1
    exact div_self hS'
  · have h_assoc1 := v0034_step11_matMul_assoc 2 3 3 2 (matMul 2 2 3 Kφ M1) Kψ (matTrans M2)
    have h_assoc2 := v0034_step11_matMul_assoc 2 2 3 2 Kφ M1 (matMul 3 3 2 Kψ (matTrans M2))
    calc
      matTrace 2 (matMul 2 3 2 (matMul 2 3 3 (matMul 2 2 3 Kφ M1) Kψ) (matTrans M2))
          = matTrace 2 (matMul 2 3 2 (matMul 2 2 3 Kφ M1) (matMul 3 3 2 Kψ (matTrans M2))) := by
              rw [h_assoc1]
      _ = matTrace 2 (matMul 2 2 2 Kφ (matMul 2 3 2 M1 (matMul 3 3 2 Kψ (matTrans M2)))) := by
              rw [h_assoc2]

end V0034Cert
