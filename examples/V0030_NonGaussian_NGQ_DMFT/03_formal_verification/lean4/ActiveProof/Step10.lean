import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step10_frechet_covariance_evolution
    (N i j : ℕ) (X Y : Mat) :
    sumN N (fun k => (X i k + Y i k) * (X j k + Y j k)) =
      sumN N (fun k => X i k * X j k) +
      sumN N (fun k => X i k * Y j k) +
      sumN N (fun k => Y i k * X j k) +
      sumN N (fun k => Y i k * Y j k) := by
  calc
    sumN N (fun k => (X i k + Y i k) * (X j k + Y j k))
        = sumN N (fun k =>
            (X i k * X j k + X i k * Y j k) +
            (Y i k * X j k + Y i k * Y j k)) := by
          apply sumN_ext
          intro k hk
          ring
    _ = (sumN N (fun k => X i k * X j k + X i k * Y j k)) +
        (sumN N (fun k => Y i k * X j k + Y i k * Y j k)) := by
          rw [sumN_plus N
            (fun k => X i k * X j k + X i k * Y j k)
            (fun k => Y i k * X j k + Y i k * Y j k)]
    _ = ((sumN N (fun k => X i k * X j k) +
          sumN N (fun k => X i k * Y j k)) +
         (sumN N (fun k => Y i k * X j k) +
          sumN N (fun k => Y i k * Y j k))) := by
          rw [sumN_plus N (fun k => X i k * X j k) (fun k => X i k * Y j k)]
          rw [sumN_plus N (fun k => Y i k * X j k) (fun k => Y i k * Y j k)]
    _ = sumN N (fun k => X i k * X j k) +
        sumN N (fun k => X i k * Y j k) +
        sumN N (fun k => Y i k * X j k) +
        sumN N (fun k => Y i k * Y j k) := by
          ring

end V0030Cert
