import DMFTFoundations

noncomputable section
namespace V0016Cert
open DMFTFoundations

theorem v0016_step06_macro_action_three_part_split
    (N B : ℕ) (hB : 0 < B)
    (lagO lagBatch Qop Qraw : ℕ → ℝ) (src : ℕ → ℝ) :
    let B_r : ℝ := (B : ℝ)
    let Spair : ℝ := sumN N (fun n => lagO n - lagBatch n)
    let SAC : ℝ := sumN N (fun n => - (1 / 2 : ℝ) * Qop n - lagO n)
    let StrajSum : ℝ :=
      sumN N (fun n => - (1 / (2 * B_r)) * Qraw n
        + (1 / 2 : ℝ) * Qop n + lagBatch n) + sumN B src
    let SGAsum : ℝ :=
      sumN N (fun n => - (1 / (2 * B_r)) * Qraw n) + sumN B src
    Spair + SAC + StrajSum = SGAsum := by
  dsimp only
  have hBreal : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB)
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h2B : (2 * (B : ℝ)) ≠ 0 := mul_ne_zero h2 hBreal
  have hACD :
      sumN N (fun n => lagO n - lagBatch n) +
        sumN N (fun n => - (1 / 2 : ℝ) * Qop n - lagO n) +
        sumN N (fun n => - (1 / (2 * (B : ℝ))) * Qraw n +
          (1 / 2 : ℝ) * Qop n + lagBatch n)
      = sumN N (fun n => - (1 / (2 * (B : ℝ))) * Qraw n) := by
    rw [← sumN_plus N (fun n => lagO n - lagBatch n)
      (fun n => - (1 / 2 : ℝ) * Qop n - lagO n)]
    rw [← sumN_plus N
      (fun n => (lagO n - lagBatch n) + (- (1 / 2 : ℝ) * Qop n - lagO n))
      (fun n => - (1 / (2 * (B : ℝ))) * Qraw n +
        (1 / 2 : ℝ) * Qop n + lagBatch n)]
    apply sumN_ext
    intro n hn
    field_simp [h2B, h2, hBreal]
    ring
  calc
    (sumN N (fun n => lagO n - lagBatch n) +
        sumN N (fun n => - (1 / 2 : ℝ) * Qop n - lagO n)) +
        (sumN N (fun n => - (1 / (2 * (B : ℝ))) * Qraw n +
          (1 / 2 : ℝ) * Qop n + lagBatch n) + sumN B src)
      = (sumN N (fun n => lagO n - lagBatch n) +
          sumN N (fun n => - (1 / 2 : ℝ) * Qop n - lagO n) +
          sumN N (fun n => - (1 / (2 * (B : ℝ))) * Qraw n +
            (1 / 2 : ℝ) * Qop n + lagBatch n)) + sumN B src := by
        ring
    _ = sumN N (fun n => - (1 / (2 * (B : ℝ))) * Qraw n) + sumN B src := by
        rw [hACD]

end V0016Cert
