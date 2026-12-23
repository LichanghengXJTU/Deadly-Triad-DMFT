import DMFTFoundations

noncomputable section

namespace V0263Cert

open DMFTFoundations

def step05_Qww (B : ℕ) (kw : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => kw b * kw b)

def step05_Qpp (B : ℕ) (kpi : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => kpi b * kpi b)

def step05_Qwp (B : ℕ) (kw kpi : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => kw b * kpi b)

def step05_Qeta (B : ℕ) (keta : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => keta b * keta b)

def step05_Qweta (B : ℕ) (kw keta : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => kw b * keta b)

def step05_Qpieta (B : ℕ) (kpi keta : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => kpi b * keta b)

theorem v0263_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_f sig_pi2 gamma : ℝ) (hsp2 : sig_pi2 ≠ 0)
    (kw kpi keta fη Fπ i_b sp_b rho_b : ℕ → ℝ)
    (hkw : ∀ b, b < B → kw b = fη b)
    (hkpi : ∀ b, b < B → kpi b = Fπ b)
    (hketa : ∀ b, b < B → keta b = i_b b + gamma * rho_b b * fη b - sp_b b) :
    (step05_Qww B kw
        = (1 / (B : ℝ)) * sumN B (fun b => (fη b) ^ 2))
    ∧ (step05_Qpp B kpi
        = (1 / (B : ℝ)) * sumN B (fun b => (Fπ b) ^ 2))
    ∧ (step05_Qwp B kw kpi
        = (1 / (B : ℝ)) * sumN B (fun b => fη b * Fπ b))
    ∧ (step05_Qeta B keta
        = (1 / (B : ℝ)) * sumN B
            (fun b => (i_b b + gamma * rho_b b * fη b - sp_b b) ^ 2))
    ∧ (step05_Qweta B kw keta
        = (1 / (B : ℝ)) * sumN B
            (fun b => fη b * (i_b b + gamma * rho_b b * fη b - sp_b b)))
    ∧ (step05_Qpieta B kpi keta
        = (1 / (B : ℝ)) * sumN B
            (fun b => Fπ b * (i_b b + gamma * rho_b b * fη b - sp_b b)))
    ∧ (sumN B (fun b => (eta_f * ((i_b b - sp_b b) + gamma * rho_b b * fη b)) ^ 2)
        = sumN B
            (fun b => (eta_f ^ 2) *
              ((i_b b - sp_b b) ^ 2
                + 2 * gamma * rho_b b * fη b * (i_b b - sp_b b)
                + (gamma ^ 2) * ((rho_b b) ^ 2) * ((fη b) ^ 2)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold step05_Qww
    apply congrArg (fun z : ℝ => (1 / (B : ℝ)) * z)
    apply sumN_ext
    intro b hb
    rw [hkw b hb]
    ring
  · unfold step05_Qpp
    apply congrArg (fun z : ℝ => (1 / (B : ℝ)) * z)
    apply sumN_ext
    intro b hb
    rw [hkpi b hb]
    ring
  · unfold step05_Qwp
    apply congrArg (fun z : ℝ => (1 / (B : ℝ)) * z)
    apply sumN_ext
    intro b hb
    rw [hkw b hb, hkpi b hb]
  · unfold step05_Qeta
    apply congrArg (fun z : ℝ => (1 / (B : ℝ)) * z)
    apply sumN_ext
    intro b hb
    rw [hketa b hb]
    ring
  · unfold step05_Qweta
    apply congrArg (fun z : ℝ => (1 / (B : ℝ)) * z)
    apply sumN_ext
    intro b hb
    rw [hkw b hb, hketa b hb]
  · unfold step05_Qpieta
    apply congrArg (fun z : ℝ => (1 / (B : ℝ)) * z)
    apply sumN_ext
    intro b hb
    rw [hkpi b hb, hketa b hb]
  · apply sumN_ext
    intro b hb
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      0 0 eta_f sig_pi2 0 0 (rho_b b) 0 0 (i_b b) (fη b) (sp_b b) gamma hsp2
    dsimp only at h38
    exact h38.1

end V0263Cert
