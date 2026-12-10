import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step08_functional_measure_pushforward
    (Q : ℕ) (w : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (q11 q12 q22 l1 l2 : ℝ)
    (hP : ∀ i, i < Q → sumN Q (fun j => P i j) = 1)
    (hw : sumN Q w = 1)
    (hdet : q11 * q22 - q12 * q12 ≠ 0) :
    (sumN Q (fun j => sumN Q (fun i => w i * P i j)) = 1) ∧
    (l1 * ((q22 / (q11 * q22 - q12 * q12)) * l1 +
        (-q12 / (q11 * q22 - q12 * q12)) * l2) +
      l2 * ((-q12 / (q11 * q22 - q12 * q12)) * l1 +
        (q11 / (q11 * q22 - q12 * q12)) * l2)
      = (q22 * l1 ^ 2 - 2 * q12 * l1 * l2 + q11 * l2 ^ 2) /
        (q11 * q22 - q12 * q12)) := by
  constructor
  · calc
      sumN Q (fun j => sumN Q (fun i => w i * P i j))
          = sumN Q (fun i => sumN Q (fun j => w i * P i j)) :=
              (sumN_comm Q Q (fun i j => w i * P i j)).symm
      _ = sumN Q (fun i => w i * sumN Q (fun j => P i j)) := by
              apply sumN_ext
              intro i hi
              exact sumN_scale_l Q (w i) (fun j => P i j)
      _ = sumN Q (fun i => w i * 1) := by
              apply sumN_ext
              intro i hi
              rw [hP i hi]
      _ = sumN Q w := by
              apply sumN_ext
              intro i hi
              ring
      _ = 1 := hw
  · field_simp [hdet] <;> ring

end V0033Cert
