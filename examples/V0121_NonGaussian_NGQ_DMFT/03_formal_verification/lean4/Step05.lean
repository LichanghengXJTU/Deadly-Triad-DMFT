import DMFTFoundations

noncomputable section

namespace V0121Cert

open DMFTFoundations

theorem v0121_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka vw vp : Vec)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    let eps_f : ℝ := (i_sp - f_sp) + gamma * rho * f_s
    let h_w : ℝ := eta_w * kc_v * rho * delta
    let h_pi : ℝ := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act
    let h_eta : ℝ := eta_f * eps_f
    ( (1 / (B : ℝ)) * sumN B (fun b => (kc b * vw b) * (kc b * vw b))
        = (1 / (B : ℝ)) * sumN B (fun b => (kc b) ^ 2 * vw b * vw b) )
    ∧ ( (1 / (B : ℝ)) * sumN B (fun b => (kc b * vw b) * (ka b * vp b))
        = (1 / (B : ℝ)) * sumN B (fun b => kc b * ka b * vw b * vp b) )
    ∧ ( (1 / (B : ℝ)) * sumN B (fun b => (ka b * vp b) * (ka b * vp b))
        = (1 / (B : ℝ)) * sumN B (fun b => (ka b) ^ 2 * vp b * vp b) )
    ∧ ( h_eta ^ 2 =
        (eta_f ^ 2) * ((i_sp - f_sp) ^ 2
          + 2 * gamma * rho * f_s * (i_sp - f_sp)
          + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2)) )
    ∧ ( h_w * h_eta =
        (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp)
          + gamma * kc_v * (rho ^ 2) * delta * f_s) )
    ∧ ( h_pi * h_eta =
        (eta_pi * eta_f / sig_pi2) *
          (ka_v * rho * delta * R_act * (i_sp - f_sp)
            + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s) )
    := by
  dsimp only
  have h38 := eq38_learned_4sector_coupled_second_moment_expansion
    eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
  rcases h38 with ⟨h_eta_sq, h_w_eta, h_pi_eta⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum :
        sumN B (fun b => (kc b * vw b) * (kc b * vw b)) =
        sumN B (fun b => (kc b) ^ 2 * vw b * vw b) := by
      apply sumN_ext
      intro i hi
      ring
    rw [hsum]
  · have hsum :
        sumN B (fun b => (kc b * vw b) * (ka b * vp b)) =
        sumN B (fun b => kc b * ka b * vw b * vp b) := by
      apply sumN_ext
      intro i hi
      ring
    rw [hsum]
  · have hsum :
        sumN B (fun b => (ka b * vp b) * (ka b * vp b)) =
        sumN B (fun b => (ka b) ^ 2 * vp b * vp b) := by
      apply sumN_ext
      intro i hi
      ring
    rw [hsum]
  · exact h_eta_sq
  · exact h_w_eta
  · exact h_pi_eta

end V0121Cert
