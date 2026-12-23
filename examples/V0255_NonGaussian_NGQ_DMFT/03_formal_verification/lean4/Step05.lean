import DMFTFoundations

noncomputable section

namespace V0255Cert

open DMFTFoundations

theorem v0255_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc_b ka_b : ℕ → ℝ) :
    sumN B (fun b => (kc_b b + ka_b b) ^ 2)
      = dot B kc_b kc_b + dot B ka_b ka_b
        + dot B kc_b ka_b + dot B ka_b kc_b := by
  unfold dot
  calc
    sumN B (fun b => (kc_b b + ka_b b) ^ 2)
      = sumN B (fun b => (((kc_b b * kc_b b + ka_b b * ka_b b)
            + kc_b b * ka_b b) + ka_b b * kc_b b)) := by
          apply sumN_ext
          intro b hb
          ring
    _ = sumN B (fun b => ((kc_b b * kc_b b + ka_b b * ka_b b)
            + kc_b b * ka_b b))
          + sumN B (fun b => ka_b b * kc_b b) := by
          exact sumN_plus B
            (fun b => (kc_b b * kc_b b + ka_b b * ka_b b)
              + kc_b b * ka_b b)
            (fun b => ka_b b * kc_b b)
    _ = (sumN B (fun b => kc_b b * kc_b b + ka_b b * ka_b b)
          + sumN B (fun b => kc_b b * ka_b b))
        + sumN B (fun b => ka_b b * kc_b b) := by
          exact congrArg
            (fun x => x + sumN B (fun b => ka_b b * kc_b b))
            (sumN_plus B
              (fun b => kc_b b * kc_b b + ka_b b * ka_b b)
              (fun b => kc_b b * ka_b b))
    _ = ((sumN B (fun b => kc_b b * kc_b b)
            + sumN B (fun b => ka_b b * ka_b b))
          + sumN B (fun b => kc_b b * ka_b b))
        + sumN B (fun b => ka_b b * kc_b b) := by
          exact congrArg
            (fun x => (x + sumN B (fun b => kc_b b * ka_b b))
              + sumN B (fun b => ka_b b * kc_b b))
            (sumN_plus B
              (fun b => kc_b b * kc_b b)
              (fun b => ka_b b * ka_b b))

end V0255Cert

end
