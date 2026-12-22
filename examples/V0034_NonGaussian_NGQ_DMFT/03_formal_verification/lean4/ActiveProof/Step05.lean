import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka kww kwp kpp : ℕ → ℝ) :
    sumN B (fun b => (kc b) ^ 2 * kww b + 2 * kc b * ka b * kwp b + (ka b) ^ 2 * kpp b)
      = sumN B (fun b => (kc b) ^ 2 * kww b)
        + 2 * sumN B (fun b => kc b * ka b * kwp b)
        + sumN B (fun b => (ka b) ^ 2 * kpp b) := by
  calc
    sumN B (fun b => (kc b) ^ 2 * kww b + 2 * kc b * ka b * kwp b + (ka b) ^ 2 * kpp b)
        = sumN B (fun b => ((kc b) ^ 2 * kww b + 2 * (kc b * ka b * kwp b)) + (ka b) ^ 2 * kpp b) := by
          apply sumN_ext
          intro b hb
          ring
    _ = sumN B (fun b => (kc b) ^ 2 * kww b + 2 * (kc b * ka b * kwp b))
          + sumN B (fun b => (ka b) ^ 2 * kpp b) := by
          exact sumN_plus B
            (fun b => (kc b) ^ 2 * kww b + 2 * (kc b * ka b * kwp b))
            (fun b => (ka b) ^ 2 * kpp b)
    _ = (sumN B (fun b => (kc b) ^ 2 * kww b)
          + sumN B (fun b => 2 * (kc b * ka b * kwp b)))
          + sumN B (fun b => (ka b) ^ 2 * kpp b) := by
          rw [sumN_plus B
            (fun b => (kc b) ^ 2 * kww b)
            (fun b => 2 * (kc b * ka b * kwp b))]
    _ = (sumN B (fun b => (kc b) ^ 2 * kww b)
          + 2 * sumN B (fun b => kc b * ka b * kwp b))
          + sumN B (fun b => (ka b) ^ 2 * kpp b) := by
          rw [sumN_scale_l B 2 (fun b => kc b * ka b * kwp b)]
    _ = sumN B (fun b => (kc b) ^ 2 * kww b)
          + 2 * sumN B (fun b => kc b * ka b * kwp b)
          + sumN B (fun b => (ka b) ^ 2 * kpp b) := by
          rfl

end V0034Cert
