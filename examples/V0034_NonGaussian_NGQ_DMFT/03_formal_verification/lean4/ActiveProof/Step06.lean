import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step06_weighted_macro_split
    (B : ℕ) (a lam hw upi traj : ℕ → ℝ) :
    (sumN B (fun b => (1 / 2 : ℝ) * (a b + lam b) ^ 2 + hw b + upi b))
      + (-(sumN B (fun b => lam b * a b + (1 / 2 : ℝ) * (lam b) ^ 2)))
      + sumN B traj
    = sumN B (fun b => (1 / 2 : ℝ) * (a b) ^ 2 + hw b + upi b + traj b) := by
  let P : ℕ → ℝ := fun b => (1 / 2 : ℝ) * (a b + lam b) ^ 2 + hw b + upi b
  let A : ℕ → ℝ := fun b => lam b * a b + (1 / 2 : ℝ) * (lam b) ^ 2
  let T : ℕ → ℝ := fun b => (1 / 2 : ℝ) * (a b) ^ 2 + hw b + upi b + traj b
  change sumN B P + (-(sumN B A)) + sumN B traj = sumN B T
  calc
    sumN B P + (-(sumN B A)) + sumN B traj
        = sumN B P + ((-1 : ℝ) * sumN B A) + sumN B traj := by ring
    _ = sumN B P + sumN B (fun b => (-1 : ℝ) * A b) + sumN B traj := by
          rw [← sumN_scale_l B (-1 : ℝ) A]
    _ = sumN B (fun b => P b + (-1 : ℝ) * A b) + sumN B traj := by
          rw [← sumN_plus B P (fun b => (-1 : ℝ) * A b)]
    _ = sumN B (fun b => (P b + (-1 : ℝ) * A b) + traj b) := by
          rw [← sumN_plus B (fun b => P b + (-1 : ℝ) * A b) traj]
    _ = sumN B T := by
          apply sumN_ext
          intro b hb
          dsimp [P, A, T]
          ring

end V0034Cert
