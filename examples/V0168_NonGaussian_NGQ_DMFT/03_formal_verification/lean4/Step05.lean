import DMFTFoundations

noncomputable section

namespace V0168Cert

open DMFTFoundations

def Step05_h_w (eta_w : ℝ) (kc rho delta : ℕ → ℝ) (b : ℕ) : ℝ :=
  eta_w * kc b * rho b * delta b

def Step05_h_pi (eta_pi sig_pi2 : ℝ) (ka rho delta R_act : ℕ → ℝ) (b : ℕ) : ℝ :=
  (eta_pi / sig_pi2) * ka b * rho b * delta b * R_act b

def Step05_eps (gamma : ℝ) (rho f_s i_sp f_sp : ℕ → ℝ) (b : ℕ) : ℝ :=
  (i_sp b - f_sp b) + gamma * rho b * f_s b

def Step05_h_eta (eta_f gamma : ℝ) (rho f_s i_sp f_sp : ℕ → ℝ) (b : ℕ) : ℝ :=
  eta_f * Step05_eps gamma rho f_s i_sp f_sp b

theorem v0168_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_w eta_pi eta_f sig_pi2 gamma : ℝ)
    (kc ka rho delta R_act i_sp f_s f_sp : ℕ → ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    (sumN B (fun b => (Step05_h_w eta_w kc rho delta b) ^ 2)
      = sumN B (fun b => eta_w ^ 2 * (kc b) ^ 2 * (rho b) ^ 2 * (delta b) ^ 2)) ∧
    (sumN B (fun b => Step05_h_w eta_w kc rho delta b *
        Step05_h_pi eta_pi sig_pi2 ka rho delta R_act b)
      = sumN B (fun b =>
          eta_w * (eta_pi / sig_pi2) * kc b * ka b *
            (rho b) ^ 2 * (delta b) ^ 2 * R_act b)) ∧
    (sumN B (fun b => (Step05_h_pi eta_pi sig_pi2 ka rho delta R_act b) ^ 2)
      = sumN B (fun b =>
          (eta_pi / sig_pi2) ^ 2 * (ka b) ^ 2 *
            (rho b) ^ 2 * (delta b) ^ 2 * (R_act b) ^ 2)) ∧
    (sumN B (fun b => (Step05_h_eta eta_f gamma rho f_s i_sp f_sp b) ^ 2)
      = sumN B (fun b =>
          eta_f ^ 2 * ((i_sp b - f_sp b) ^ 2 +
            2 * gamma * rho b * f_s b * (i_sp b - f_sp b) +
            gamma ^ 2 * (rho b) ^ 2 * (f_s b) ^ 2))) ∧
    (sumN B (fun b => Step05_h_w eta_w kc rho delta b *
        Step05_h_eta eta_f gamma rho f_s i_sp f_sp b)
      = sumN B (fun b =>
          eta_w * eta_f * (kc b * rho b * delta b * (i_sp b - f_sp b) +
            gamma * kc b * (rho b) ^ 2 * delta b * f_s b))) ∧
    (sumN B (fun b => Step05_h_pi eta_pi sig_pi2 ka rho delta R_act b *
        Step05_h_eta eta_f gamma rho f_s i_sp f_sp b)
      = sumN B (fun b =>
          eta_pi * eta_f / sig_pi2 *
            (ka b * rho b * delta b * R_act b * (i_sp b - f_sp b) +
              gamma * ka b * (rho b) ^ 2 * delta b * R_act b * f_s b))) := by
  constructor
  · apply sumN_ext
    intro b hb
    unfold Step05_h_w
    ring
  constructor
  · apply sumN_ext
    intro b hb
    unfold Step05_h_w Step05_h_pi
    ring
  constructor
  · apply sumN_ext
    intro b hb
    unfold Step05_h_pi
    ring
  constructor
  · apply sumN_ext
    intro b hb
    have H := eq38_learned_4sector_coupled_second_moment_expansion
      eta_w eta_pi eta_f sig_pi2 (kc b) (ka b) (rho b) (delta b) (R_act b)
      (i_sp b) (f_s b) (f_sp b) gamma hsp2
    dsimp only at H
    have hsq := H.1
    simpa [Step05_h_w, Step05_h_pi, Step05_h_eta, Step05_eps] using hsq
  constructor
  · apply sumN_ext
    intro b hb
    have H := eq38_learned_4sector_coupled_second_moment_expansion
      eta_w eta_pi eta_f sig_pi2 (kc b) (ka b) (rho b) (delta b) (R_act b)
      (i_sp b) (f_s b) (f_sp b) gamma hsp2
    dsimp only at H
    have hcross := H.2.1
    simpa [Step05_h_w, Step05_h_pi, Step05_h_eta, Step05_eps] using hcross
  · apply sumN_ext
    intro b hb
    have H := eq38_learned_4sector_coupled_second_moment_expansion
      eta_w eta_pi eta_f sig_pi2 (kc b) (ka b) (rho b) (delta b) (R_act b)
      (i_sp b) (f_s b) (f_sp b) gamma hsp2
    dsimp only at H
    have hcross := H.2.2
    simpa [Step05_h_w, Step05_h_pi, Step05_h_eta, Step05_eps] using hcross

end V0168Cert

end
