import DMFTFoundations

noncomputable section

namespace V0259Cert

open DMFTFoundations

theorem v0259_ngq_step05_trace_Q_parameters
    (B : ℕ)
    (Fw Fpi Feta : ℕ → ℝ)
    (cww cwpi cpipi ceta cweta cpieta : ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    (sumN B (fun b => Fw b * Fw b) = sumN B (fun b => (Fw b) ^ 2)) ∧
    (sumN B (fun b => Fpi b * Fpi b) = sumN B (fun b => (Fpi b) ^ 2)) ∧
    (sumN B (fun b => Fw b * Fpi b) = sumN B (fun b => Fpi b * Fw b)) ∧
    (sumN B (fun b => Feta b * Feta b) = sumN B (fun b => (Feta b) ^ 2)) ∧
    (sumN B (fun b => Fw b * Feta b) = sumN B (fun b => Feta b * Fw b)) ∧
    (sumN B (fun b => Fpi b * Feta b) = sumN B (fun b => Feta b * Fpi b)) ∧
    (sumN B (fun b =>
        cww * Fw b * Fw b
        + cwpi * (Fw b * Fpi b + Fpi b * Fw b)
        + cpipi * Fpi b * Fpi b
        + ceta * Feta b * Feta b
        + cweta * (Fw b * Feta b + Feta b * Fw b)
        + cpieta * (Fpi b * Feta b + Feta b * Fpi b))
      =
      sumN B (fun b =>
        cww * (Fw b) ^ 2
        + 2 * cwpi * (Fw b * Fpi b)
        + cpipi * (Fpi b) ^ 2
        + ceta * (Feta b) ^ 2
        + 2 * cweta * (Fw b * Feta b)
        + 2 * cpieta * (Fpi b * Feta b))) ∧
    ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2 =
      (eta_f ^ 2) *
        ((i_sp - f_sp) ^ 2
          + 2 * gamma * rho * f_s * (i_sp - f_sp)
          + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
    ((eta_w * kc_v * rho * delta) *
        (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
      (eta_w * eta_f) *
        (kc_v * rho * delta * (i_sp - f_sp)
          + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
    (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) *
        (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
      (eta_pi * eta_f / sig_pi2) *
        (ka_v * rho * delta * R_act * (i_sp - f_sp)
          + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply sumN_ext
    intro b hb
    ring
  · apply sumN_ext
    intro b hb
    ring
  · apply sumN_ext
    intro b hb
    ring
  · apply sumN_ext
    intro b hb
    ring
  · apply sumN_ext
    intro b hb
    ring
  · apply sumN_ext
    intro b hb
    ring
  · apply sumN_ext
    intro b hb
    ring
  · have h38 := eq38_learned_4sector_coupled_second_moment_expansion
        eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
    exact h38.1
  · have h38 := eq38_learned_4sector_coupled_second_moment_expansion
        eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
    exact h38.2.1
  · have h38 := eq38_learned_4sector_coupled_second_moment_expansion
        eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
    exact h38.2.2

end V0259Cert
