import DMFTFoundations

noncomputable section

namespace V0091Cert

open DMFTFoundations

theorem v0091_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka chiw chipi : Vec) :
    (1 / (B : ℝ)) *
        sumN B (fun b =>
          (kc b * chiw b) ^ 2 + (ka b * chipi b) ^ 2 +
            (kc b * chiw b) * (ka b * chipi b)) =
      (1 / (B : ℝ)) * sumN B (fun b => kc b ^ 2 * chiw b ^ 2) +
        (1 / (B : ℝ)) * sumN B (fun b => ka b ^ 2 * chipi b ^ 2) +
        (1 / (B : ℝ)) * sumN B (fun b => kc b * ka b * chiw b * chipi b) := by
  have hgram :
      sumN B (fun b =>
          (kc b * chiw b) ^ 2 + (ka b * chipi b) ^ 2 +
            (kc b * chiw b) * (ka b * chipi b)) =
        sumN B (fun b =>
          kc b ^ 2 * chiw b ^ 2 + ka b ^ 2 * chipi b ^ 2 +
            kc b * ka b * chiw b * chipi b) := by
    apply sumN_ext
    intro i hi
    ring
  have hsplit1 :
      sumN B (fun b =>
          kc b ^ 2 * chiw b ^ 2 + ka b ^ 2 * chipi b ^ 2 +
            kc b * ka b * chiw b * chipi b) =
        sumN B (fun b => kc b ^ 2 * chiw b ^ 2 + ka b ^ 2 * chipi b ^ 2) +
          sumN B (fun b => kc b * ka b * chiw b * chipi b) := by
    exact sumN_plus B
      (fun b => kc b ^ 2 * chiw b ^ 2 + ka b ^ 2 * chipi b ^ 2)
      (fun b => kc b * ka b * chiw b * chipi b)
  have hsplit2 :
      sumN B (fun b => kc b ^ 2 * chiw b ^ 2 + ka b ^ 2 * chipi b ^ 2) =
        sumN B (fun b => kc b ^ 2 * chiw b ^ 2) +
          sumN B (fun b => ka b ^ 2 * chipi b ^ 2) := by
    exact sumN_plus B
      (fun b => kc b ^ 2 * chiw b ^ 2)
      (fun b => ka b ^ 2 * chipi b ^ 2)
  rw [hgram, hsplit1, hsplit2]
  ring

end V0091Cert
