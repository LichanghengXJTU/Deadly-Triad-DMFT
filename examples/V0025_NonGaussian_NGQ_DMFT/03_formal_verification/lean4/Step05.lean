import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

theorem v0025_ngq_step05_trace_Q_parameters
    (B : ℕ)
    (kc ka rho delta R : ℕ → ℝ)
    (sig_pi2 : ℝ)
    (hspi : sig_pi2 ≠ 0) :
    ((1 / (B : ℝ)) *
        sumN B (fun b => (kc b * rho b * delta b) * (kc b * rho b * delta b))
      = (1 / (B : ℝ)) *
        sumN B (fun b => kc b ^ 2 * rho b ^ 2 * delta b ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (kc b * rho b * delta b) *
            (ka b * rho b * delta b * R b / sig_pi2))
      = (1 / (B : ℝ)) *
        sumN B (fun b =>
          kc b * ka b * rho b ^ 2 * delta b ^ 2 * R b / sig_pi2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (ka b * rho b * delta b * R b / sig_pi2) *
            (ka b * rho b * delta b * R b / sig_pi2))
      = (1 / (B : ℝ)) *
        sumN B (fun b =>
          ka b ^ 2 * rho b ^ 2 * delta b ^ 2 * R b ^ 2 / sig_pi2 ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (ka b * rho b * delta b * R b / sig_pi2) *
            (kc b * rho b * delta b))
      = (1 / (B : ℝ)) *
        sumN B (fun b =>
          kc b * ka b * rho b ^ 2 * delta b ^ 2 * R b / sig_pi2)) := by
  constructor
  · have hsum :
        sumN B (fun b => (kc b * rho b * delta b) * (kc b * rho b * delta b))
          = sumN B (fun b => kc b ^ 2 * rho b ^ 2 * delta b ^ 2) := by
      apply sumN_ext
      intro b hb
      ring
    rw [hsum]
  · constructor
    · have hsum :
          sumN B (fun b =>
            (kc b * rho b * delta b) *
              (ka b * rho b * delta b * R b / sig_pi2))
            = sumN B (fun b =>
              kc b * ka b * rho b ^ 2 * delta b ^ 2 * R b / sig_pi2) := by
        apply sumN_ext
        intro b hb
        field_simp [hspi]
        ring
      rw [hsum]
    · constructor
      · have hsum :
            sumN B (fun b =>
              (ka b * rho b * delta b * R b / sig_pi2) *
                (ka b * rho b * delta b * R b / sig_pi2))
              = sumN B (fun b =>
                ka b ^ 2 * rho b ^ 2 * delta b ^ 2 * R b ^ 2 / sig_pi2 ^ 2) := by
          apply sumN_ext
          intro b hb
          field_simp [hspi]
          ring
        rw [hsum]
      · have hsum :
            sumN B (fun b =>
              (ka b * rho b * delta b * R b / sig_pi2) *
                (kc b * rho b * delta b))
              = sumN B (fun b =>
                kc b * ka b * rho b ^ 2 * delta b ^ 2 * R b / sig_pi2) := by
          apply sumN_ext
          intro b hb
          field_simp [hspi]
          ring
        rw [hsum]

end V0025Cert

end
