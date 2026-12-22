import DMFTFoundations

noncomputable section

namespace V0099Cert

open DMFTFoundations

def Step05_uw (kc gw : ℕ → ℝ) : ℕ → ℝ := fun b => kc b * gw b

def Step05_up (ka gp : ℕ → ℝ) : ℕ → ℝ := fun b => ka b * gp b

def Step05_Qww (B : ℕ) (K : ℕ → ℕ → ℝ) (kc gw : ℕ → ℝ) : ℝ :=
  blin B B K (Step05_uw kc gw) (Step05_uw kc gw)

def Step05_Qpp (B : ℕ) (K : ℕ → ℕ → ℝ) (ka gp : ℕ → ℝ) : ℝ :=
  blin B B K (Step05_up ka gp) (Step05_up ka gp)

def Step05_Qwp (B : ℕ) (K : ℕ → ℕ → ℝ) (kc ka gw gp : ℕ → ℝ) : ℝ :=
  blin B B K (Step05_uw kc gw) (Step05_up ka gp)

def Step05_eq38_statement
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ) : Prop :=
  let eps_f := (i_sp - f_sp) + gamma * rho * f_s
  let h_w := eta_w * kc_v * rho * delta
  let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act
  let h_eta := eta_f * eps_f
  (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
  (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
  (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))

theorem v0099_ngq_step05_trace_Q_parameters
    (B : ℕ) (K : ℕ → ℕ → ℝ) (kc ka gw gp : ℕ → ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    Step05_Qww B K kc gw =
      sumN B (fun b => sumN B (fun c => (kc b * kc c) * (gw b * gw c) * K b c)) ∧
    Step05_Qpp B K ka gp =
      sumN B (fun b => sumN B (fun c => (ka b * ka c) * (gp b * gp c) * K b c)) ∧
    Step05_Qwp B K kc ka gw gp =
      sumN B (fun b => sumN B (fun c => (kc b * ka c) * (gw b * gp c) * K b c)) ∧
    Step05_eq38_statement eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · unfold Step05_Qww blin Step05_uw
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    dsimp only
    ring
  · unfold Step05_Qpp blin Step05_up
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    dsimp only
    ring
  · unfold Step05_Qwp blin Step05_uw Step05_up
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    dsimp only
    ring
  · unfold Step05_eq38_statement
    exact eq38_learned_4sector_coupled_second_moment_expansion eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2

end V0099Cert

end
