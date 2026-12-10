import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

def step05_scaleMat (c : ℝ) (M : Mat) : Mat :=
  fun i j => c * M i j

def step05_gramTrace (N : ℕ) (M : Mat) : ℝ :=
  sumN N (fun i => sumN N (fun j => M j i * M j i))

def step05_crossTrace (N : ℕ) (H U : Mat) : ℝ :=
  sumN N (fun i => sumN N (fun j => H j i * U j i))

theorem v0032_ngq_step05_trace_Q_parameters
    (N : ℕ) (kc ka : ℝ) (H U : Mat) :
    (step05_gramTrace N (step05_scaleMat kc H) -
        kc ^ 2 * step05_gramTrace N H) +
      (step05_gramTrace N (step05_scaleMat ka U) -
        ka ^ 2 * step05_gramTrace N U) +
      (step05_crossTrace N (step05_scaleMat kc H) (step05_scaleMat ka U) -
        kc * ka * step05_crossTrace N H U) = 0 := by
  have hww :
      step05_gramTrace N (step05_scaleMat kc H) =
        kc ^ 2 * step05_gramTrace N H := by
    dsimp only [step05_gramTrace, step05_scaleMat]
    calc
      sumN N (fun i => sumN N (fun j => (kc * H j i) * (kc * H j i)))
          = sumN N (fun i => kc ^ 2 * sumN N (fun j => H j i * H j i)) := by
              apply sumN_ext
              intro i hi
              rw [← sumN_scale_l N (kc ^ 2) (fun j => H j i * H j i)]
              apply sumN_ext
              intro j hj
              ring
      _ = kc ^ 2 * sumN N (fun i => sumN N (fun j => H j i * H j i)) := by
              rw [sumN_scale_l]
  have hpp :
      step05_gramTrace N (step05_scaleMat ka U) =
        ka ^ 2 * step05_gramTrace N U := by
    dsimp only [step05_gramTrace, step05_scaleMat]
    calc
      sumN N (fun i => sumN N (fun j => (ka * U j i) * (ka * U j i)))
          = sumN N (fun i => ka ^ 2 * sumN N (fun j => U j i * U j i)) := by
              apply sumN_ext
              intro i hi
              rw [← sumN_scale_l N (ka ^ 2) (fun j => U j i * U j i)]
              apply sumN_ext
              intro j hj
              ring
      _ = ka ^ 2 * sumN N (fun i => sumN N (fun j => U j i * U j i)) := by
              rw [sumN_scale_l]
  have hwp :
      step05_crossTrace N (step05_scaleMat kc H) (step05_scaleMat ka U) =
        kc * ka * step05_crossTrace N H U := by
    dsimp only [step05_crossTrace, step05_scaleMat]
    calc
      sumN N (fun i => sumN N (fun j => (kc * H j i) * (ka * U j i)))
          = sumN N (fun i => (kc * ka) * sumN N (fun j => H j i * U j i)) := by
              apply sumN_ext
              intro i hi
              rw [← sumN_scale_l N (kc * ka) (fun j => H j i * U j i)]
              apply sumN_ext
              intro j hj
              ring
      _ = (kc * ka) * sumN N (fun i => sumN N (fun j => H j i * U j i)) := by
              rw [sumN_scale_l]
  rw [hww, hpp, hwp]
  ring

end V0032Cert

end
