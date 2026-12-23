import DMFTFoundations

noncomputable section

namespace V0238Cert

open DMFTFoundations

def step05_Fw (kc W : ℕ → ℝ) : ℕ → ℝ :=
  fun b => kc b * W b

def step05_Fpi (ka P : ℕ → ℝ) : ℕ → ℝ :=
  fun b => ka b * P b

def step05_Feta (eta_f eps : ℕ → ℝ) : ℕ → ℝ :=
  fun b => eta_f b * eps b

def step05_eps (i_sp f_sp gamma rho f_s : ℕ → ℝ) : ℕ → ℝ :=
  fun b => (i_sp b - f_sp b) + gamma b * rho b * f_s b

def step05_hw (eta_w kc rho delta : ℕ → ℝ) : ℕ → ℝ :=
  fun b => eta_w b * kc b * rho b * delta b

def step05_hpi (eta_pi sig2 ka rho delta R_act : ℕ → ℝ) : ℕ → ℝ :=
  fun b => (eta_pi b / sig2 b) * ka b * rho b * delta b * R_act b

def step05_Qww (B : ℕ) (kc W : ℕ → ℝ) : ℝ :=
  sumN B (fun b => step05_Fw kc W b * step05_Fw kc W b)

def step05_Qppi (B : ℕ) (ka P : ℕ → ℝ) : ℝ :=
  sumN B (fun b => step05_Fpi ka P b * step05_Fpi ka P b)

def step05_Qwpi (B : ℕ) (kc ka W P : ℕ → ℝ) : ℝ :=
  sumN B (fun b => step05_Fw kc W b * step05_Fpi ka P b)

def step05_Qetaeta (B : ℕ) (eta_f eps : ℕ → ℝ) : ℝ :=
  sumN B (fun b => step05_Feta eta_f eps b * step05_Feta eta_f eps b)

def step05_Qhweta (B : ℕ) (eta_w kc rho delta : ℕ → ℝ) (eta_f eps : ℕ → ℝ) : ℝ :=
  sumN B (fun b => step05_hw eta_w kc rho delta b * step05_Feta eta_f eps b)

def step05_Qhpieta
    (B : ℕ) (eta_pi sig2 ka rho delta R_act : ℕ → ℝ) (eta_f eps : ℕ → ℝ) : ℝ :=
  sumN B (fun b => step05_hpi eta_pi sig2 ka rho delta R_act b * step05_Feta eta_f eps b)

theorem v0238_ngq_step05_trace_Q_parameters
    (B : ℕ)
    (kc ka W P : ℕ → ℝ)
    (eta_w eta_pi eta_f sig2 rho delta R_act i_sp f_s f_sp gamma : ℕ → ℝ)
    (h_sig2 : ∀ b, b < B → sig2 b ≠ 0) :
    step05_Qww B kc W = sumN B (fun b => kc b ^ 2 * W b ^ 2) ∧
    step05_Qppi B ka P = sumN B (fun b => ka b ^ 2 * P b ^ 2) ∧
    step05_Qwpi B kc ka W P = sumN B (fun b => kc b * ka b * W b * P b) ∧
    step05_Qetaeta B eta_f (step05_eps i_sp f_sp gamma rho f_s) =
      sumN B (fun b => eta_f b ^ 2 * ((i_sp b - f_sp b) ^ 2 +
        2 * gamma b * rho b * f_s b * (i_sp b - f_sp b) +
        gamma b ^ 2 * rho b ^ 2 * f_s b ^ 2)) ∧
    step05_Qhweta B eta_w kc rho delta eta_f (step05_eps i_sp f_sp gamma rho f_s) =
      sumN B (fun b => eta_w b * eta_f b *
        (kc b * rho b * delta b * (i_sp b - f_sp b) +
         gamma b * kc b * rho b ^ 2 * delta b * f_s b)) ∧
    step05_Qhpieta B eta_pi sig2 ka rho delta R_act eta_f
        (step05_eps i_sp f_sp gamma rho f_s) =
      sumN B (fun b => (eta_pi b * eta_f b / sig2 b) *
        (ka b * rho b * delta b * R_act b * (i_sp b - f_sp b) +
         gamma b * ka b * rho b ^ 2 * delta b * R_act b * f_s b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold step05_Qww step05_Fw
    apply sumN_ext
    intro b hb
    ring
  · unfold step05_Qppi step05_Fpi
    apply sumN_ext
    intro b hb
    ring
  · unfold step05_Qwpi step05_Fw step05_Fpi
    apply sumN_ext
    intro b hb
    ring
  · unfold step05_Qetaeta step05_Feta step05_eps
    apply sumN_ext
    intro b hb
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      (eta_w b) (eta_pi b) (eta_f b) (sig2 b) (kc b) (ka b)
      (rho b) (delta b) (R_act b) (i_sp b) (f_s b) (f_sp b) (gamma b)
      (h_sig2 b hb)
    dsimp only at h38
    have hsq := h38.1
    calc
      eta_f b * ((i_sp b - f_sp b) + gamma b * rho b * f_s b) *
          (eta_f b * ((i_sp b - f_sp b) + gamma b * rho b * f_s b)) =
          (eta_f b * ((i_sp b - f_sp b) + gamma b * rho b * f_s b)) ^ 2 := by
            ring
      _ = eta_f b ^ 2 * ((i_sp b - f_sp b) ^ 2 +
            2 * gamma b * rho b * f_s b * (i_sp b - f_sp b) +
            gamma b ^ 2 * rho b ^ 2 * f_s b ^ 2) := hsq
  · unfold step05_Qhweta step05_hw step05_Feta step05_eps
    apply sumN_ext
    intro b hb
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      (eta_w b) (eta_pi b) (eta_f b) (sig2 b) (kc b) (ka b)
      (rho b) (delta b) (R_act b) (i_sp b) (f_s b) (f_sp b) (gamma b)
      (h_sig2 b hb)
    dsimp only at h38
    exact h38.2.1
  · unfold step05_Qhpieta step05_hpi step05_Feta step05_eps
    apply sumN_ext
    intro b hb
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      (eta_w b) (eta_pi b) (eta_f b) (sig2 b) (kc b) (ka b)
      (rho b) (delta b) (R_act b) (i_sp b) (f_s b) (f_sp b) (gamma b)
      (h_sig2 b hb)
    dsimp only at h38
    exact h38.2.2

end V0238Cert
