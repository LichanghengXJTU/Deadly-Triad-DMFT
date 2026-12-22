import DMFTFoundations

noncomputable section

namespace V0096Cert

open DMFTFoundations

theorem v0096_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka : ℕ → ℝ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ b d, b < B → d < B → K b d = K d b) :
    (sumN B (fun b => sumN B (fun d => (kc b + ka b) * K b d * (kc d + ka d))) =
      sumN B (fun b => sumN B (fun d => kc b * K b d * kc d))
      + sumN B (fun b => sumN B (fun d => ka b * K b d * ka d))
      + 2 * sumN B (fun b => sumN B (fun d => kc b * K b d * ka d))) ∧
    (sumN B (fun b => (kc b + ka b) ^ 2 * K b b) =
      sumN B (fun b => (kc b) ^ 2 * K b b)
      + sumN B (fun b => (ka b) ^ 2 * K b b)
      + 2 * sumN B (fun b => kc b * ka b * K b b)) := by
  constructor
  · have hInner : ∀ b : ℕ,
        sumN B (fun d => (kc b + ka b) * K b d * (kc d + ka d))
        = (sumN B (fun d => kc b * K b d * kc d)
            + sumN B (fun d => kc b * K b d * ka d))
          + (sumN B (fun d => ka b * K b d * kc d)
             + sumN B (fun d => ka b * K b d * ka d)) := by
      intro b
      have hpoint :
          sumN B (fun d => (kc b + ka b) * K b d * (kc d + ka d))
          = sumN B (fun d =>
              (kc b * K b d * kc d + kc b * K b d * ka d)
              + (ka b * K b d * kc d + ka b * K b d * ka d)) := by
        apply sumN_ext
        intro d hd
        ring
      rw [hpoint]
      rw [sumN_plus B
        (fun d => kc b * K b d * kc d + kc b * K b d * ka d)
        (fun d => ka b * K b d * kc d + ka b * K b d * ka d)]
      rw [sumN_plus B
        (fun d => kc b * K b d * kc d)
        (fun d => kc b * K b d * ka d)]
      rw [sumN_plus B
        (fun d => ka b * K b d * kc d)
        (fun d => ka b * K b d * ka d)]
    have hOuter :
        sumN B (fun b => sumN B (fun d => (kc b + ka b) * K b d * (kc d + ka d)))
        = sumN B (fun b =>
            (sumN B (fun d => kc b * K b d * kc d)
              + sumN B (fun d => kc b * K b d * ka d))
            + (sumN B (fun d => ka b * K b d * kc d)
               + sumN B (fun d => ka b * K b d * ka d))) := by
      apply sumN_ext
      intro b hb
      exact hInner b
    have hExpand :
        sumN B (fun b => sumN B (fun d => (kc b + ka b) * K b d * (kc d + ka d)))
        = (sumN B (fun b => sumN B (fun d => kc b * K b d * kc d))
            + sumN B (fun b => sumN B (fun d => kc b * K b d * ka d)))
          + (sumN B (fun b => sumN B (fun d => ka b * K b d * kc d))
             + sumN B (fun b => sumN B (fun d => ka b * K b d * ka d))) := by
      rw [hOuter]
      rw [sumN_plus B
        (fun b => sumN B (fun d => kc b * K b d * kc d)
                   + sumN B (fun d => kc b * K b d * ka d))
        (fun b => sumN B (fun d => ka b * K b d * kc d)
                   + sumN B (fun d => ka b * K b d * ka d))]
      rw [sumN_plus B
        (fun b => sumN B (fun d => kc b * K b d * kc d))
        (fun b => sumN B (fun d => kc b * K b d * ka d))]
      rw [sumN_plus B
        (fun b => sumN B (fun d => ka b * K b d * kc d))
        (fun b => sumN B (fun d => ka b * K b d * ka d))]
    have hSym :
        sumN B (fun b => sumN B (fun d => kc b * K b d * ka d))
        = sumN B (fun b => sumN B (fun d => ka b * K b d * kc d)) := by
      rw [sumN_comm B B (fun b d => kc b * K b d * ka d)]
      apply sumN_ext
      intro d hd
      apply sumN_ext
      intro b hb
      rw [hK b d hb hd]
      ring
    calc
      sumN B (fun b => sumN B (fun d => (kc b + ka b) * K b d * (kc d + ka d)))
          = (sumN B (fun b => sumN B (fun d => kc b * K b d * kc d))
              + sumN B (fun b => sumN B (fun d => kc b * K b d * ka d)))
            + (sumN B (fun b => sumN B (fun d => ka b * K b d * kc d))
               + sumN B (fun b => sumN B (fun d => ka b * K b d * ka d))) := hExpand
      _ = (sumN B (fun b => sumN B (fun d => kc b * K b d * kc d))
              + sumN B (fun b => sumN B (fun d => ka b * K b d * ka d)))
            + (sumN B (fun b => sumN B (fun d => kc b * K b d * ka d))
               + sumN B (fun b => sumN B (fun d => ka b * K b d * kc d))) := by ring
      _ = (sumN B (fun b => sumN B (fun d => kc b * K b d * kc d))
              + sumN B (fun b => sumN B (fun d => ka b * K b d * ka d)))
            + (sumN B (fun b => sumN B (fun d => kc b * K b d * ka d))
               + sumN B (fun b => sumN B (fun d => kc b * K b d * ka d))) := by rw [← hSym]
      _ = sumN B (fun b => sumN B (fun d => kc b * K b d * kc d))
            + sumN B (fun b => sumN B (fun d => ka b * K b d * ka d))
            + 2 * sumN B (fun b => sumN B (fun d => kc b * K b d * ka d)) := by ring
  · have hDiagPoint :
        sumN B (fun b => (kc b + ka b) ^ 2 * K b b)
        = sumN B (fun b =>
            (kc b ^ 2 * K b b + ka b ^ 2 * K b b)
            + 2 * (kc b * ka b * K b b)) := by
      apply sumN_ext
      intro b hb
      ring
    rw [hDiagPoint]
    rw [sumN_plus B
      (fun b => kc b ^ 2 * K b b + ka b ^ 2 * K b b)
      (fun b => 2 * (kc b * ka b * K b b))]
    rw [sumN_plus B
      (fun b => kc b ^ 2 * K b b)
      (fun b => ka b ^ 2 * K b b)]
    rw [sumN_scale_l B 2 (fun b => kc b * ka b * K b b)]

end V0096Cert
