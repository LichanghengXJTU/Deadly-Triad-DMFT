import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

private def step11_matMul (k : ℕ) (A B : Mat) : Mat :=
  fun i j => sumN k (fun l => A i l * B l j)

private def step11_trace (n : ℕ) (A : Mat) : ℝ :=
  sumN n (fun i => A i i)

private def step11_frob (m n : ℕ) (A B : Mat) : ℝ :=
  sumN m (fun i => sumN n (fun j => A i j * B i j))

theorem v0035_ngq_step11_cramer_quenched_and_gram_isometry
    (R : ℝ) (rate : ℕ → ℝ) (N : ℕ)
    (hZ : sumN N (fun q => Real.exp (-R * rate q)) ≠ 0)
    (K M1 Kpsi M2 : Mat) :
    (sumN N (fun q =>
      Real.exp (-R * rate q) / sumN N (fun q' => Real.exp (-R * rate q'))) = 1) ∧
    (step11_frob 2 3
      (step11_matMul 2 K M1)
      (step11_matMul 3 M2 (fun i j => Kpsi j i))
     =
     step11_trace 2
      (step11_matMul 3
        (step11_matMul 2 K M1)
        (step11_matMul 3 Kpsi (fun i j => M2 j i)))) := by
  constructor
  · calc
      sumN N (fun q => Real.exp (-R * rate q) / sumN N (fun q' => Real.exp (-R * rate q')))
          = sumN N (fun q => Real.exp (-R * rate q) * (sumN N (fun q' => Real.exp (-R * rate q')))⁻¹) := by
              apply sumN_ext
              intro q hq
              rw [div_eq_mul_inv]
      _ = (sumN N (fun q => Real.exp (-R * rate q))) * (sumN N (fun q' => Real.exp (-R * rate q')))⁻¹ := by
              rw [sumN_scale_r]
      _ = 1 := by
              exact mul_inv_cancel₀ hZ
  · dsimp [step11_frob, step11_trace, step11_matMul, sumN]
    ring

end V0035Cert
