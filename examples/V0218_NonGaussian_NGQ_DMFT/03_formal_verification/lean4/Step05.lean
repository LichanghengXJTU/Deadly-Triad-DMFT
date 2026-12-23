import DMFTFoundations

noncomputable section

namespace V0218Cert

open DMFTFoundations

theorem v0218_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka sigpi2 : ℝ)
    (rho Delta Ftr Ract : ℕ → ℝ)
    (hB : 0 < B) (hsig : sigpi2 ≠ 0) :
    (1 / (B : ℝ)) * sumN B (fun b => (kc * rho b * Delta b) ^ 2) =
      (kc ^ 2 / (B : ℝ)) * sumN B (fun b => (rho b) ^ 2 * (Delta b) ^ 2) ∧
    (1 / (B : ℝ)) * sumN B (fun b => (ka * Ftr b * rho b * Delta b * Ract b / sigpi2) ^ 2) =
      (ka ^ 2 / (B : ℝ)) * sumN B (fun b => (Ftr b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Ract b) ^ 2 / sigpi2 ^ 2) ∧
    (1 / (B : ℝ)) * sumN B (fun b => (kc * rho b * Delta b) * (ka * Ftr b * rho b * Delta b * Ract b / sigpi2)) =
      (kc * ka / (B : ℝ)) * sumN B (fun b => Ftr b * (rho b) ^ 2 * (Delta b) ^ 2 * Ract b / sigpi2) := by
  constructor
  · have h1 : sumN B (fun b => (kc * rho b * Delta b) ^ 2) =
        sumN B (fun b => kc ^ 2 * ((rho b) ^ 2 * (Delta b) ^ 2)) := by
      apply sumN_ext
      intro b hb
      ring
    rw [h1, sumN_scale_l]
    ring
  · constructor
    · have h2 : sumN B (fun b => (ka * Ftr b * rho b * Delta b * Ract b / sigpi2) ^ 2) =
          sumN B (fun b => ka ^ 2 * ((Ftr b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Ract b) ^ 2 / sigpi2 ^ 2)) := by
        apply sumN_ext
        intro b hb
        field_simp [hsig]
        ring
      rw [h2, sumN_scale_l]
      ring
    · have h3 : sumN B (fun b => (kc * rho b * Delta b) * (ka * Ftr b * rho b * Delta b * Ract b / sigpi2)) =
          sumN B (fun b => kc * ka * (Ftr b * (rho b) ^ 2 * (Delta b) ^ 2 * Ract b / sigpi2)) := by
        apply sumN_ext
        intro b hb
        field_simp [hsig]
        ring
      rw [h3, sumN_scale_l]
      ring

end V0218Cert
