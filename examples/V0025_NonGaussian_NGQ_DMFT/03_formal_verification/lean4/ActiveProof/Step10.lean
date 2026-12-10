import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step10_frechet_covariance_evolution
    (N : ℕ) (Z D : Mat) :
    (fun i j : ℕ =>
      sumN N (fun k : ℕ => (Z i k + D i k) * (Z j k + D j k)))
    =
    (fun i j : ℕ =>
      sumN N (fun k : ℕ => Z i k * Z j k) +
      sumN N (fun k : ℕ => Z i k * D j k) +
      sumN N (fun k : ℕ => D i k * Z j k) +
      sumN N (fun k : ℕ => D i k * D j k)) := by
  funext i
  funext j
  calc
    sumN N (fun k : ℕ => (Z i k + D i k) * (Z j k + D j k))
        = sumN N (fun k : ℕ =>
            (Z i k * Z j k + Z i k * D j k) +
            (D i k * Z j k + D i k * D j k)) := by
          apply sumN_ext
          intro k hk
          ring
    _ = sumN N (fun k : ℕ => Z i k * Z j k + Z i k * D j k)
          + sumN N (fun k : ℕ => D i k * Z j k + D i k * D j k) := by
          rw [sumN_plus]
    _ = (sumN N (fun k : ℕ => Z i k * Z j k)
          + sumN N (fun k : ℕ => Z i k * D j k))
          + (sumN N (fun k : ℕ => D i k * Z j k)
          + sumN N (fun k : ℕ => D i k * D j k)) := by
          rw [sumN_plus, sumN_plus]
    _ = sumN N (fun k : ℕ => Z i k * Z j k)
          + sumN N (fun k : ℕ => Z i k * D j k)
          + sumN N (fun k : ℕ => D i k * Z j k)
          + sumN N (fun k : ℕ => D i k * D j k) := by
          ring

end V0025Cert
