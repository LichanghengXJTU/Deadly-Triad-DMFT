import DMFTFoundations

noncomputable section

namespace V0164Cert

open DMFTFoundations

theorem v0164_ngq_step05_trace_Q_parameters
    (B : ℕ)
    (F rho delta R K : ℕ → ℝ)
    (sig_pi inv_sig2 : ℝ)
    (hinv : inv_sig2 = (sig_pi ^ 2)⁻¹) :
    ((1 / (B : ℝ)) * sumN B
        (fun b => (F b * (rho b * delta b)) ^ 2 * K b)
      = (1 / (B : ℝ)) * sumN B
        (fun b => (F b) ^ 2 * (rho b) ^ 2 * (delta b) ^ 2 * K b)) ∧
    ((1 / (B : ℝ)) * sumN B
        (fun b => (rho b * delta b * R b * inv_sig2) ^ 2 * K b)
      = (1 / (B : ℝ)) * sumN B
        (fun b => (rho b) ^ 2 * (delta b) ^ 2 * (R b) ^ 2 * inv_sig2 ^ 2 * K b)) ∧
    ((1 / (B : ℝ)) * sumN B
        (fun b => (F b * (rho b * delta b)) * (rho b * delta b * R b * inv_sig2) * K b)
      = (1 / (B : ℝ)) * sumN B
        (fun b => F b * (rho b) ^ 2 * (delta b) ^ 2 * R b * inv_sig2 * K b)) := by
  have h38 := eq38_learned_4sector_coupled_second_moment_expansion
    (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)
    (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ)
    (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro b hb
    ring
  · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro b hb
    ring
  · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro b hb
    ring

end V0164Cert
