import DMFTFoundations
noncomputable section
namespace V0258Cert
open DMFTFoundations

def step05_qww_integrand (kc Bww : ℕ → ℝ) (b : ℕ) : ℝ :=
  kc b * (kc b * Bww b)

def step05_qwp_integrand (kc ka Bwp : ℕ → ℝ) (b : ℕ) : ℝ :=
  kc b * (ka b * Bwp b)

def step05_qpp_integrand (ka Bpp : ℕ → ℝ) (b : ℕ) : ℝ :=
  ka b * (ka b * Bpp b)

def step05_trace_expansion (kc ka Bww Bwp Bpp : ℕ → ℝ) (b : ℕ) : ℝ :=
  (kc b * kc b * Bww b)
    + (kc b * ka b * Bwp b)
    + (kc b * ka b * Bwp b)
    + (ka b * ka b * Bpp b)

theorem v0258_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka Bww Bwp Bpp : ℕ → ℝ) :
    sumN B (fun b => step05_trace_expansion kc ka Bww Bwp Bpp b)
      = dot B kc (fun b => kc b * Bww b)
        + 2 * dot B kc (fun b => ka b * Bwp b)
        + dot B ka (fun b => ka b * Bpp b) := by
  have h38 := eq38_learned_4sector_coupled_second_moment_expansion
    (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)
    (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ)
    (by norm_num : (1 : ℝ) ≠ 0)
  have hpoint : ∀ b, b < B →
      step05_trace_expansion kc ka Bww Bwp Bpp b
        = step05_qww_integrand kc Bww b
          + 2 * step05_qwp_integrand kc ka Bwp b
          + step05_qpp_integrand ka Bpp b := by
    intro b hb
    unfold step05_trace_expansion step05_qww_integrand step05_qwp_integrand step05_qpp_integrand
    ring
  calc
    sumN B (fun b => step05_trace_expansion kc ka Bww Bwp Bpp b)
        = sumN B (fun b =>
            (step05_qww_integrand kc Bww b
              + 2 * step05_qwp_integrand kc ka Bwp b)
              + step05_qpp_integrand ka Bpp b) :=
          sumN_ext B _ _ hpoint
    _ = sumN B (fun b =>
            step05_qww_integrand kc Bww b
              + 2 * step05_qwp_integrand kc ka Bwp b)
          + sumN B (fun b => step05_qpp_integrand ka Bpp b) :=
          sumN_plus B
            (fun b => step05_qww_integrand kc Bww b
              + 2 * step05_qwp_integrand kc ka Bwp b)
            (fun b => step05_qpp_integrand ka Bpp b)
    _ = (sumN B (fun b => step05_qww_integrand kc Bww b)
          + sumN B (fun b => 2 * step05_qwp_integrand kc ka Bwp b))
          + sumN B (fun b => step05_qpp_integrand ka Bpp b) := by
          rw [sumN_plus]
    _ = (sumN B (fun b => step05_qww_integrand kc Bww b)
          + 2 * sumN B (fun b => step05_qwp_integrand kc ka Bwp b))
          + sumN B (fun b => step05_qpp_integrand ka Bpp b) := by
          rw [sumN_scale_l]
    _ = dot B kc (fun b => kc b * Bww b)
          + 2 * dot B kc (fun b => ka b * Bwp b)
          + dot B ka (fun b => ka b * Bpp b) := by
          unfold dot step05_qww_integrand step05_qwp_integrand step05_qpp_integrand
          rfl
end V0258Cert
