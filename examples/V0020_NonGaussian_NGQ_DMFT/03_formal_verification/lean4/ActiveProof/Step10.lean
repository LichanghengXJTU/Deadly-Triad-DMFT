import DMFTFoundations

noncomputable section

namespace V0020Cert
open DMFTFoundations

private def step10_zz1 (p1 p2 : ℝ) (z1 z2 : Vec) : Vec :=
  fun i => z1 i - (p1 * z1 i + p2 * z2 i)

private def step10_zz2 (p1 p2 : ℝ) (z1 z2 : Vec) : Vec :=
  fun i => z2 i - (p1 * z1 i + p2 * z2 i)

private def step10_dd1 (p1 p2 : ℝ) (d1 d2 : Vec) : Vec :=
  fun i => d1 i - (p1 * d1 i + p2 * d2 i)

private def step10_dd2 (p1 p2 : ℝ) (d1 d2 : Vec) : Vec :=
  fun i => d2 i - (p1 * d1 i + p2 * d2 i)

private def step10_yy1 (p1 p2 : ℝ) (z1 z2 d1 d2 : Vec) : Vec :=
  fun i =>
    (z1 i + d1 i) -
      ((p1 * z1 i + p2 * z2 i) + (p1 * d1 i + p2 * d2 i))

private def step10_yy2 (p1 p2 : ℝ) (z1 z2 d1 d2 : Vec) : Vec :=
  fun i =>
    (z2 i + d2 i) -
      ((p1 * z1 i + p2 * z2 i) + (p1 * d1 i + p2 * d2 i))

private def step10_sigZZ (p1 p2 : ℝ) (z1 z2 : Vec) : Mat :=
  fun i j =>
    p1 * (step10_zz1 p1 p2 z1 z2 i * step10_zz1 p1 p2 z1 z2 j) +
    p2 * (step10_zz2 p1 p2 z1 z2 i * step10_zz2 p1 p2 z1 z2 j)

private def step10_sigDD (p1 p2 : ℝ) (d1 d2 : Vec) : Mat :=
  fun i j =>
    p1 * (step10_dd1 p1 p2 d1 d2 i * step10_dd1 p1 p2 d1 d2 j) +
    p2 * (step10_dd2 p1 p2 d1 d2 i * step10_dd2 p1 p2 d1 d2 j)

private def step10_cng (p1 p2 : ℝ) (z1 z2 d1 d2 : Vec) : Mat :=
  fun i j =>
    p1 * (step10_zz1 p1 p2 z1 z2 i * step10_dd1 p1 p2 d1 d2 j) +
    p2 * (step10_zz2 p1 p2 z1 z2 i * step10_dd2 p1 p2 d1 d2 j)

private def step10_sigNext (p1 p2 : ℝ) (z1 z2 d1 d2 : Vec) : Mat :=
  fun i j =>
    p1 * (step10_yy1 p1 p2 z1 z2 d1 d2 i * step10_yy1 p1 p2 z1 z2 d1 d2 j) +
    p2 * (step10_yy2 p1 p2 z1 z2 d1 d2 i * step10_yy2 p1 p2 z1 z2 d1 d2 j)

private def step10_mat_add (A B : Mat) : Mat :=
  fun i j => A i j + B i j

private def step10_mat_transpose (A : Mat) : Mat :=
  fun i j => A j i

theorem v0020_ngq_step10_frechet_covariance_evolution
    (N : ℕ) (p1 p2 : ℝ) (z1 z2 d1 d2 : Vec)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    step10_sigNext p1 p2 z1 z2 d1 d2 =
      step10_mat_add
        (step10_mat_add
          (step10_sigZZ p1 p2 z1 z2)
          (step10_cng p1 p2 z1 z2 d1 d2))
        (step10_mat_add
          (step10_mat_transpose (step10_cng p1 p2 z1 z2 d1 d2))
          (step10_sigDD p1 p2 d1 d2)) := by
  funext i
  funext j
  simp only [step10_sigNext, step10_sigZZ, step10_sigDD, step10_cng,
    step10_mat_add, step10_mat_transpose,
    step10_yy1, step10_yy2, step10_zz1, step10_zz2, step10_dd1, step10_dd2]
  ring

end V0020Cert
