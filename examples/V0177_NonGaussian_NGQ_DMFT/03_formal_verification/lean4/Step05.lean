import DMFTFoundations

noncomputable section

namespace V0177Cert

open DMFTFoundations

def step05_batchSum (B : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  sumN B (fun b => sumN B (fun c => f b c))

def step05_QwwAmp (N B : ℕ) (eta_w kc : ℝ) (gw : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) : ℝ :=
  (eta_w ^ 2 / (N : ℝ)) *
    step05_batchSum B
      (fun b c => (kc * gw b) * (kc * gw c) * K b c)

def step05_QwwFactor (N B : ℕ) (eta_w kc : ℝ) (gw : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) : ℝ :=
  (eta_w ^ 2 / (N : ℝ)) *
    step05_batchSum B
      (fun b c => (kc * kc) * (gw b * gw c) * K b c)

def step05_QppAmp (M B : ℕ) (eta_pi : ℝ) (ka gp : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) : ℝ :=
  (eta_pi ^ 2 / (M : ℝ)) *
    step05_batchSum B
      (fun b c => (ka b * gp b) * (ka c * gp c) * K b c)

def step05_QppFactor (M B : ℕ) (eta_pi : ℝ) (ka gp : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) : ℝ :=
  (eta_pi ^ 2 / (M : ℝ)) *
    step05_batchSum B
      (fun b c => (ka b * ka c) * (gp b * gp c) * K b c)

def step05_QwpAmp (N M B : ℕ) (eta_w eta_pi kc : ℝ)
    (ka gw gp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (eta_w * eta_pi / Real.sqrt ((N : ℝ) * (M : ℝ))) *
    step05_batchSum B
      (fun b c => (kc * gw b) * (ka c * gp c) * K b c)

def step05_QwpFactor (N M B : ℕ) (eta_w eta_pi kc : ℝ)
    (ka gw gp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (eta_w * eta_pi / Real.sqrt ((N : ℝ) * (M : ℝ))) *
    step05_batchSum B
      (fun b c => kc * ka c * gw b * gp c * K b c)

theorem v0177_ngq_step05_trace_Q_parameters
    (N M B : ℕ) (eta_w eta_pi kc : ℝ)
    (ka gw gp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    step05_QwwAmp N B eta_w kc gw K =
        step05_QwwFactor N B eta_w kc gw K ∧
      step05_QppAmp M B eta_pi ka gp K =
        step05_QppFactor M B eta_pi ka gp K ∧
      step05_QwpAmp N M B eta_w eta_pi kc ka gw gp K =
        step05_QwpFactor N M B eta_w eta_pi kc ka gw gp K := by
  have h38 := eq38_learned_4sector_coupled_second_moment_expansion
    1 1 1 1 1 1 1 1 1 1 1 1 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hww :
      step05_batchSum B
          (fun b c => (kc * gw b) * (kc * gw c) * K b c) =
        step05_batchSum B
          (fun b c => (kc * kc) * (gw b * gw c) * K b c) := by
    unfold step05_batchSum
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    ring
  have hpp :
      step05_batchSum B
          (fun b c => (ka b * gp b) * (ka c * gp c) * K b c) =
        step05_batchSum B
          (fun b c => (ka b * ka c) * (gp b * gp c) * K b c) := by
    unfold step05_batchSum
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    ring
  have hwp :
      step05_batchSum B
          (fun b c => (kc * gw b) * (ka c * gp c) * K b c) =
        step05_batchSum B
          (fun b c => kc * ka c * gw b * gp c * K b c) := by
    unfold step05_batchSum
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold step05_QwwAmp step05_QwwFactor
    exact congrArg (fun x : ℝ => (eta_w ^ 2 / (N : ℝ)) * x) hww
  · unfold step05_QppAmp step05_QppFactor
    exact congrArg (fun x : ℝ => (eta_pi ^ 2 / (M : ℝ)) * x) hpp
  · unfold step05_QwpAmp step05_QwpFactor
    exact congrArg
      (fun x : ℝ =>
        (eta_w * eta_pi / Real.sqrt ((N : ℝ) * (M : ℝ))) * x)
      hwp

end V0177Cert
