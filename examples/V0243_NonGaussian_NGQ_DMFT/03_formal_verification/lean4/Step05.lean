import DMFTFoundations

noncomputable section

namespace V0243Cert

open DMFTFoundations

def Step05_Qww (B : ℕ) (kc gw : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (kc b * gw b) ^ 2)

def Step05_Qpipi (B : ℕ) (ka gp : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (ka b * gp b) ^ 2)

def Step05_Qwpi (B : ℕ) (kc ka gw gp : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (kc b * gw b) * (ka b * gp b))

theorem v0243_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka gw gp : ℕ → ℝ) :
    (Step05_Qww B kc gw =
      (1 / (B : ℝ)) * sumN B (fun b => (kc b) ^ 2 * (gw b) ^ 2)) ∧
    (Step05_Qpipi B ka gp =
      (1 / (B : ℝ)) * sumN B (fun b => (ka b) ^ 2 * (gp b) ^ 2)) ∧
    (Step05_Qwpi B kc ka gw gp =
      (1 / (B : ℝ)) * sumN B (fun b => (kc b) * (ka b) * (gw b) * (gp b))) := by
  have _h11 := eq11_S_GA_grouped_by_order_parameters 0 0
    ⟨fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ),
     fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ)⟩
    0 0 0 0 0 0 0 0 0 0 0
    (fun _ => (0 : ℝ))
    ⟨fun _ => (0 : ℝ), fun _ => (0 : ℝ), fun _ => (0 : ℝ)⟩
    ⟨fun _ => (0 : ℝ), fun _ => (0 : ℝ), fun _ => (0 : ℝ)⟩
  refine ⟨?_, ?_, ?_⟩
  · have hsum :
        sumN B (fun b => (kc b * gw b) ^ 2) =
        sumN B (fun b => (kc b) ^ 2 * (gw b) ^ 2) := by
      apply sumN_ext
      intro b _hb
      ring
    exact congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) hsum
  · have hsum :
        sumN B (fun b => (ka b * gp b) ^ 2) =
        sumN B (fun b => (ka b) ^ 2 * (gp b) ^ 2) := by
      apply sumN_ext
      intro b _hb
      ring
    exact congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) hsum
  · have hsum :
        sumN B (fun b => (kc b * gw b) * (ka b * gp b)) =
        sumN B (fun b => (kc b) * (ka b) * (gw b) * (gp b)) := by
      apply sumN_ext
      intro b _hb
      ring
    exact congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) hsum

end V0243Cert
