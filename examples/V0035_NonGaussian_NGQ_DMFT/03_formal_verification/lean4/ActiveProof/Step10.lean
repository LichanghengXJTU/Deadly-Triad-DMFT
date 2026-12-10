import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

private abbrev step10_wsum (B : ℕ) (p : ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  sumN B (fun b => p b * f b)

private abbrev step10_cov (B : ℕ) (p : ℕ → ℝ) (c : ℝ) (x y : ℕ → Vec) : Mat :=
  fun m n => c * step10_wsum B p (fun b => x b m * y b n)

private abbrev step10_transpose (A : Mat) : Mat :=
  fun m n => A n m

theorem v0035_ngq_step10_frechet_covariance_evolution
    (B : ℕ) (p : ℕ → ℝ) (c : ℝ)
    (z dz : ℕ → Vec) (zbar dzbar : Vec) :
    step10_cov B p c
      (fun b m => (z b m + dz b m) - (zbar m + dzbar m))
      (fun b m => (z b m + dz b m) - (zbar m + dzbar m))
    =
    step10_cov B p c
      (fun b m => z b m - zbar m)
      (fun b m => z b m - zbar m)
    + step10_cov B p c
      (fun b m => z b m - zbar m)
      (fun b m => dz b m - dzbar m)
    + step10_transpose
      (step10_cov B p c
        (fun b m => z b m - zbar m)
        (fun b m => dz b m - dzbar m))
    + step10_cov B p c
      (fun b m => dz b m - dzbar m)
      (fun b m => dz b m - dzbar m) := by
  funext m n
  simp only [step10_cov, step10_wsum, step10_transpose]
  change c * sumN B (fun b =>
      p b * (((z b m + dz b m) - (zbar m + dzbar m)) *
        ((z b n + dz b n) - (zbar n + dzbar n)))) =
    c * sumN B (fun b => p b * ((z b m - zbar m) * (z b n - zbar n))) +
    c * sumN B (fun b => p b * ((z b m - zbar m) * (dz b n - dzbar n))) +
    c * sumN B (fun b => p b * ((z b n - zbar n) * (dz b m - dzbar m))) +
    c * sumN B (fun b => p b * ((dz b m - dzbar m) * (dz b n - dzbar n)))
  have hsum :
      sumN B (fun b =>
        p b * (((z b m + dz b m) - (zbar m + dzbar m)) *
          ((z b n + dz b n) - (zbar n + dzbar n)))) =
      sumN B (fun b => p b * ((z b m - zbar m) * (z b n - zbar n))) +
      sumN B (fun b => p b * ((z b m - zbar m) * (dz b n - dzbar n))) +
      sumN B (fun b => p b * ((z b n - zbar n) * (dz b m - dzbar m))) +
      sumN B (fun b => p b * ((dz b m - dzbar m) * (dz b n - dzbar n))) := by
    calc
      sumN B (fun b =>
        p b * (((z b m + dz b m) - (zbar m + dzbar m)) *
          ((z b n + dz b n) - (zbar n + dzbar n)))) =
          sumN B (fun b =>
            p b * ((z b m - zbar m) * (z b n - zbar n)) +
            p b * ((z b m - zbar m) * (dz b n - dzbar n)) +
            p b * ((z b n - zbar n) * (dz b m - dzbar m)) +
            p b * ((dz b m - dzbar m) * (dz b n - dzbar n))) := by
        apply sumN_ext
        intro b hb
        ring
      _ =
          sumN B (fun b => p b * ((z b m - zbar m) * (z b n - zbar n))) +
          sumN B (fun b => p b * ((z b m - zbar m) * (dz b n - dzbar n))) +
          sumN B (fun b => p b * ((z b n - zbar n) * (dz b m - dzbar m))) +
          sumN B (fun b => p b * ((dz b m - dzbar m) * (dz b n - dzbar n))) := by
        rw [sumN_plus, sumN_plus, sumN_plus]
  rw [hsum]
  ring

end V0035Cert
