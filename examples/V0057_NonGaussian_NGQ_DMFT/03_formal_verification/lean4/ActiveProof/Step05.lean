import DMFTFoundations

noncomputable section

namespace V0057Cert

open DMFTFoundations

theorem v0057_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka qw qp : ℕ → ℝ) :
    sumN B (fun b => (kc b * qw b + ka b * qp b) ^ 2) =
      sumN B (fun b => (kc b) ^ 2 * (qw b) ^ 2) +
        2 * sumN B (fun b => kc b * ka b * qw b * qp b) +
          sumN B (fun b => (ka b) ^ 2 * (qp b) ^ 2) := by
  calc
    sumN B (fun b => (kc b * qw b + ka b * qp b) ^ 2)
        = sumN B (fun b => (kc b) ^ 2 * (qw b) ^ 2
            + 2 * (kc b * ka b * qw b * qp b)
            + (ka b) ^ 2 * (qp b) ^ 2) := by
          apply sumN_ext
          intro b hb
          ring
    _ = sumN B (fun b => (kc b) ^ 2 * (qw b) ^ 2
            + 2 * (kc b * ka b * qw b * qp b))
          + sumN B (fun b => (ka b) ^ 2 * (qp b) ^ 2) := by
          exact sumN_plus B
            (fun b => (kc b) ^ 2 * (qw b) ^ 2
              + 2 * (kc b * ka b * qw b * qp b))
            (fun b => (ka b) ^ 2 * (qp b) ^ 2)
    _ = (sumN B (fun b => (kc b) ^ 2 * (qw b) ^ 2)
          + sumN B (fun b => 2 * (kc b * ka b * qw b * qp b)))
          + sumN B (fun b => (ka b) ^ 2 * (qp b) ^ 2) := by
          rw [sumN_plus B
            (fun b => (kc b) ^ 2 * (qw b) ^ 2)
            (fun b => 2 * (kc b * ka b * qw b * qp b))]
    _ = (sumN B (fun b => (kc b) ^ 2 * (qw b) ^ 2)
          + 2 * sumN B (fun b => kc b * ka b * qw b * qp b))
          + sumN B (fun b => (ka b) ^ 2 * (qp b) ^ 2) := by
          rw [sumN_scale_l B 2 (fun b => kc b * ka b * qw b * qp b)]

end V0057Cert
