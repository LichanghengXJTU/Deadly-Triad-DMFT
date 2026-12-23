import DMFTFoundations

noncomputable section

namespace V0189Cert

open DMFTFoundations

theorem v0189_ngq_step05_trace_Q_parameters
    (B : ℕ) (Aww App Awp : ℝ)
    (kc ka f1 f2 : ℕ → ℝ) :
    sumN B (fun b =>
        Aww * (kc b * f1 b) * (kc b * f1 b)
      + App * (ka b * f2 b) * (ka b * f2 b)
      + 2 * Awp * (kc b * f1 b) * (ka b * f2 b))
    =
    Aww * sumN B (fun b => (kc b) ^ 2 * (f1 b) ^ 2)
    + App * sumN B (fun b => (ka b) ^ 2 * (f2 b) ^ 2)
    + 2 * Awp * sumN B (fun b => kc b * ka b * f1 b * f2 b) := by
  have _h11 := eq11_S_GA_grouped_by_order_parameters
    0 0
    ({ mat_pp := fun _ _ => (0 : ℝ),
       mat_pp' := fun _ _ => (0 : ℝ),
       mat_p'p' := fun _ _ => (0 : ℝ),
       mat_ppsi := fun _ _ => (0 : ℝ),
       mat_p'psi := fun _ _ => (0 : ℝ),
       mat_ss := fun _ _ => (0 : ℝ) } : KernelBlocks)
    0 0 0 0 0 0 0 0 0 0 0
    (fun _ : ℕ => (0 : ℝ))
    ({ p_w := fun _ : ℕ => (0 : ℝ),
       p_pi := fun _ : ℕ => (0 : ℝ),
       p_mu := fun _ : ℕ => (0 : ℝ) } : Param3)
    ({ p_w := fun _ : ℕ => (0 : ℝ),
       p_pi := fun _ : ℕ => (0 : ℝ),
       p_mu := fun _ : ℕ => (0 : ℝ) } : Param3)
  let p : ℕ → ℝ := fun b => (kc b) ^ 2 * (f1 b) ^ 2
  let q : ℕ → ℝ := fun b => (ka b) ^ 2 * (f2 b) ^ 2
  let r : ℕ → ℝ := fun b => kc b * ka b * f1 b * f2 b
  have h_point : ∀ b, b < B →
      (Aww * (kc b * f1 b) * (kc b * f1 b)
       + App * (ka b * f2 b) * (ka b * f2 b)
       + 2 * Awp * (kc b * f1 b) * (ka b * f2 b))
      =
      (Aww * p b + (App * q b + 2 * Awp * r b)) := by
    intro b _hb
    dsimp [p, q, r]
    ring
  calc
    sumN B (fun b =>
        Aww * (kc b * f1 b) * (kc b * f1 b)
      + App * (ka b * f2 b) * (ka b * f2 b)
      + 2 * Awp * (kc b * f1 b) * (ka b * f2 b))
      = sumN B (fun b => Aww * p b + (App * q b + 2 * Awp * r b)) := by
        apply sumN_ext
        intro b hb
        exact h_point b hb
    _ = sumN B (fun b => Aww * p b)
        + sumN B (fun b => App * q b + 2 * Awp * r b) := by
        rw [sumN_plus]
    _ = Aww * sumN B p + (App * sumN B q + 2 * Awp * sumN B r) := by
        rw [sumN_scale_l, sumN_plus, sumN_scale_l, sumN_scale_l]
    _ = Aww * sumN B (fun b => (kc b) ^ 2 * (f1 b) ^ 2)
        + App * sumN B (fun b => (ka b) ^ 2 * (f2 b) ^ 2)
        + 2 * Awp * sumN B (fun b => kc b * ka b * f1 b * f2 b) := by
        dsimp [p, q, r]
        ring

end V0189Cert
