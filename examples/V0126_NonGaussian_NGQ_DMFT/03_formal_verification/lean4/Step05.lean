import DMFTFoundations

noncomputable section

namespace V0126Cert

open DMFTFoundations

theorem v0126_ngq_step05_trace_Q_parameters
    (B : ℕ) (hB : 0 < B)
    (kc ka uw up : ℕ → ℝ) :
    ((1 / (B : ℝ)) * sumN B (fun b => kc b ^ 2 * uw b ^ 2)
      + 2 * ((1 / (B : ℝ)) * sumN B (fun b => kc b * ka b * uw b * up b))
      + (1 / (B : ℝ)) * sumN B (fun b => ka b ^ 2 * up b ^ 2))
    = (1 / (B : ℝ)) * sumN B (fun b => (kc b * uw b + ka b * up b) ^ 2) := by
  let p : ℕ → ℝ := fun b => kc b ^ 2 * uw b ^ 2
  let m : ℕ → ℝ := fun b => kc b * ka b * uw b * up b
  let r : ℕ → ℝ := fun b => ka b ^ 2 * up b ^ 2
  have hm : sumN B (fun b => 2 * m b) = 2 * sumN B m := by
    rw [sumN_scale_l B 2 m]
  have hsplit0 :
      sumN B p + 2 * sumN B m
        = sumN B (fun b => p b + 2 * m b) := by
    rw [← hm]
    rw [← sumN_plus B p (fun b => 2 * m b)]
  have hsplit :
      sumN B p + 2 * sumN B m + sumN B r
        = sumN B (fun b => p b + 2 * m b + r b) := by
    rw [hsplit0]
    rw [← sumN_plus B (fun b => p b + 2 * m b) r]
  have hpoint :
      sumN B (fun b => p b + 2 * m b + r b)
        = sumN B (fun b => (kc b * uw b + ka b * up b) ^ 2) := by
    refine sumN_ext B
      (fun b => p b + 2 * m b + r b)
      (fun b => (kc b * uw b + ka b * up b) ^ 2) ?_
    intro b hb
    dsimp [p, m, r]
    ring
  have hmid :
      sumN B p + 2 * sumN B m + sumN B r
        = sumN B (fun b => (kc b * uw b + ka b * up b) ^ 2) := by
    rw [hsplit, hpoint]
  calc
    ((1 / (B : ℝ)) * sumN B (fun b => kc b ^ 2 * uw b ^ 2)
      + 2 * ((1 / (B : ℝ)) * sumN B (fun b => kc b * ka b * uw b * up b))
      + (1 / (B : ℝ)) * sumN B (fun b => ka b ^ 2 * up b ^ 2))
        = (1 / (B : ℝ)) * (sumN B p + 2 * sumN B m + sumN B r) := by
          dsimp [p, m, r]
          ring
    _ = (1 / (B : ℝ)) * sumN B (fun b => (kc b * uw b + ka b * up b) ^ 2) := by
          rw [hmid]

end V0126Cert
