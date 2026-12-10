import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

private def step10_matAdd (A B : Mat) : Mat :=
  fun i j => A i j + B i j

private def step10_matTranspose (A : Mat) : Mat :=
  fun i j => A j i

private def step10_matMul (N : ℕ) (A B : Mat) : Mat :=
  fun i j => sumN N (fun k => A i k * B k j)

theorem v0033_ngq_step10_frechet_covariance_evolution
    (N : ℕ) (Z D : Mat)
    (p1 p2 p3 z1 z2 z3 dz1 dz2 dz3 : ℝ)
    (hden : p1 + p2 + p3 ≠ 0) :
    ( (step10_matMul N (step10_matAdd Z D)
          (step10_matTranspose (step10_matAdd Z D)),
        (p1 * (z1 + dz1) + p2 * (z2 + dz2) + p3 * (z3 + dz3))
          / (p1 + p2 + p3)) : Mat × ℝ )
    =
    ( (step10_matAdd
          (step10_matAdd
            (step10_matAdd
              (step10_matMul N Z (step10_matTranspose Z))
              (step10_matMul N Z (step10_matTranspose D)))
            (step10_matMul N D (step10_matTranspose Z)))
          (step10_matMul N D (step10_matTranspose D)),
        (p1 * z1 + p2 * z2 + p3 * z3) / (p1 + p2 + p3)
          + (p1 * dz1 + p2 * dz2 + p3 * dz3) / (p1 + p2 + p3))
      : Mat × ℝ ) := by
  refine Prod.ext ?_ ?_
  · funext i j
    unfold step10_matMul step10_matAdd step10_matTranspose
    dsimp only
    have hZZZD :
        sumN N (fun k => Z i k * Z j k + Z i k * D j k)
          = sumN N (fun k => Z i k * Z j k)
            + sumN N (fun k => Z i k * D j k) := by
      exact sumN_plus N (fun k => Z i k * Z j k) (fun k => Z i k * D j k)
    have hDZD :
        sumN N (fun k => D i k * Z j k + D i k * D j k)
          = sumN N (fun k => D i k * Z j k)
            + sumN N (fun k => D i k * D j k) := by
      exact sumN_plus N (fun k => D i k * Z j k) (fun k => D i k * D j k)
    calc
      sumN N (fun k => (Z i k + D i k) * (Z j k + D j k))
          = sumN N (fun k =>
              (Z i k * Z j k + Z i k * D j k)
                + (D i k * Z j k + D i k * D j k)) := by
            apply sumN_ext
            intro k hk
            ring
      _ = sumN N (fun k => Z i k * Z j k + Z i k * D j k)
            + sumN N (fun k => D i k * Z j k + D i k * D j k) := by
            exact sumN_plus N
              (fun k => Z i k * Z j k + Z i k * D j k)
              (fun k => D i k * Z j k + D i k * D j k)
      _ = (sumN N (fun k => Z i k * Z j k)
              + sumN N (fun k => Z i k * D j k))
            + (sumN N (fun k => D i k * Z j k)
              + sumN N (fun k => D i k * D j k)) := by
            rw [hZZZD, hDZD]
      _ = ((sumN N (fun k => Z i k * Z j k)
              + sumN N (fun k => Z i k * D j k))
            + sumN N (fun k => D i k * Z j k))
            + sumN N (fun k => D i k * D j k) := by
            ring
  · dsimp only
    field_simp [hden]
    ring

end V0033Cert
