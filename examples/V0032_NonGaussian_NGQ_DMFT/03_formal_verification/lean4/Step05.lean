import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step05_trace_Q_parameters
    (N M B : ℕ)
    (kc ka rho Delta Rratio : ℕ → ℝ)
    (X : Param3)
    (hka : ∀ b, b < B → ka b = 1) :
    (((B : ℝ)⁻¹) * sumN B (fun b => (kc b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) =
      ((B : ℝ)⁻¹) * sumN B (fun b => (kc b * rho b * Delta b) ^ 2)) ∧
    (((B : ℝ)⁻¹) * sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rratio b) ^ 2) =
      ((B : ℝ)⁻¹) * sumN B (fun b => (ka b * rho b * Delta b * Rratio b) ^ 2)) ∧
    (((B : ℝ)⁻¹) * sumN B (fun b => kc b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * Rratio b) =
      ((B : ℝ)⁻¹) * sumN B (fun b => (kc b * rho b * Delta b) * (ka b * rho b * Delta b * Rratio b))) ∧
    (((B : ℝ)⁻¹) * sumN B (fun b => ka b * kc b * (rho b) ^ 2 * (Delta b) ^ 2 * Rratio b) =
      ((B : ℝ)⁻¹) * sumN B (fun b => (ka b * rho b * Delta b * Rratio b) * (kc b * rho b * Delta b))) ∧
    (((B : ℝ)⁻¹) * sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rratio b) ^ 2) =
      ((B : ℝ)⁻¹) * sumN B (fun b => (rho b) ^ 2 * (Delta b) ^ 2 * (Rratio b) ^ 2)) ∧
    (dot N X.p_w X.p_w = sumN N (fun i => (X.p_w i) ^ 2)) ∧
    (dot M X.p_pi X.p_pi = sumN M (fun i => (X.p_pi i) ^ 2)) ∧
    (dot M X.p_mu X.p_mu = sumN M (fun i => (X.p_mu i) ^ 2)) ∧
    (dot M X.p_pi X.p_mu = dot M X.p_mu X.p_pi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 :
        sumN B (fun b => (kc b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) =
        sumN B (fun b => (kc b * rho b * Delta b) ^ 2) := by
      apply sumN_ext
      intro b hb
      ring
    exact congrArg (fun t : ℝ => ((B : ℝ)⁻¹) * t) h1
  · have h2 :
        sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rratio b) ^ 2) =
        sumN B (fun b => (ka b * rho b * Delta b * Rratio b) ^ 2) := by
      apply sumN_ext
      intro b hb
      ring
    exact congrArg (fun t : ℝ => ((B : ℝ)⁻¹) * t) h2
  · have h3 :
        sumN B (fun b => kc b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * Rratio b) =
        sumN B (fun b => (kc b * rho b * Delta b) * (ka b * rho b * Delta b * Rratio b)) := by
      apply sumN_ext
      intro b hb
      ring
    exact congrArg (fun t : ℝ => ((B : ℝ)⁻¹) * t) h3
  · have h4 :
        sumN B (fun b => ka b * kc b * (rho b) ^ 2 * (Delta b) ^ 2 * Rratio b) =
        sumN B (fun b => (ka b * rho b * Delta b * Rratio b) * (kc b * rho b * Delta b)) := by
      apply sumN_ext
      intro b hb
      ring
    exact congrArg (fun t : ℝ => ((B : ℝ)⁻¹) * t) h4
  · have h5 :
        sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rratio b) ^ 2) =
        sumN B (fun b => (rho b) ^ 2 * (Delta b) ^ 2 * (Rratio b) ^ 2) := by
      apply sumN_ext
      intro b hb
      rw [hka b hb]
      ring
    exact congrArg (fun t : ℝ => ((B : ℝ)⁻¹) * t) h5
  · unfold dot
    apply sumN_ext
    intro i hi
    ring
  · unfold dot
    apply sumN_ext
    intro i hi
    ring
  · unfold dot
    apply sumN_ext
    intro i hi
    ring
  · unfold dot
    apply sumN_ext
    intro i hi
    ring

end V0032Cert
