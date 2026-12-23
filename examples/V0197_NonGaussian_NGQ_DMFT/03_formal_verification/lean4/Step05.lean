import DMFTFoundations

noncomputable section

namespace V0197Cert

open DMFTFoundations

theorem v0197_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka : ℕ → ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    sumN B (fun b =>
        (eta_w * kc_v * rho * delta * kc b +
          eta_f * ((i_sp - f_sp) + gamma * rho * f_s) * ka b) ^ 2) =
      (eta_w * kc_v * rho * delta) ^ 2 * sumN B (fun b => kc b ^ 2) +
        2 * ((eta_w * eta_f) *
          (kc_v * rho * delta * (i_sp - f_sp) +
            gamma * kc_v * (rho ^ 2) * delta * f_s)) *
          sumN B (fun b => kc b * ka b) +
        ((eta_f ^ 2) *
          ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) +
            (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) *
          sumN B (fun b => ka b ^ 2) := by
  let c1 : ℝ := eta_w * kc_v * rho * delta
  let c2 : ℝ := eta_f * ((i_sp - f_sp) + gamma * rho * f_s)
  have h38 := eq38_learned_4sector_coupled_second_moment_expansion
    eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
  have hcross : c1 * c2 =
      (eta_w * eta_f) *
        (kc_v * rho * delta * (i_sp - f_sp) +
          gamma * kc_v * (rho ^ 2) * delta * f_s) := by
    simpa [c1, c2] using h38.2.1
  have heta2 : c2 ^ 2 =
      (eta_f ^ 2) *
        ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) +
          (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2)) := by
    simpa [c1, c2] using h38.1
  have hquad :
      ∀ d1 d2 : ℝ,
        sumN B (fun b => (d1 * kc b + d2 * ka b) ^ 2) =
          d1 ^ 2 * sumN B (fun b => kc b ^ 2) +
            2 * (d1 * d2) * sumN B (fun b => kc b * ka b) +
            d2 ^ 2 * sumN B (fun b => ka b ^ 2) := by
    intro d1 d2
    let F : ℕ → ℝ := fun b => (d1 * kc b + d2 * ka b) ^ 2
    let G : ℕ → ℝ := fun b =>
      d1 ^ 2 * (kc b) ^ 2 +
        2 * (d1 * d2) * (kc b * ka b) +
        d2 ^ 2 * (ka b) ^ 2
    have hFG : sumN B F = sumN B G := by
      apply sumN_ext
      intro b _
      dsimp [F, G]
      ring
    calc
      sumN B (fun b => (d1 * kc b + d2 * ka b) ^ 2)
          = sumN B G := by simpa [F] using hFG
      _ = sumN B (fun b =>
            (d1 ^ 2 * (kc b) ^ 2 + 2 * (d1 * d2) * (kc b * ka b)) +
              d2 ^ 2 * (ka b) ^ 2) := by
          dsimp [G]
      _ = sumN B (fun b =>
              d1 ^ 2 * (kc b) ^ 2 + 2 * (d1 * d2) * (kc b * ka b)) +
            sumN B (fun b => d2 ^ 2 * (ka b) ^ 2) := by
          rw [sumN_plus]
      _ = (d1 ^ 2 * sumN B (fun b => kc b ^ 2) +
            2 * (d1 * d2) * sumN B (fun b => kc b * ka b)) +
            d2 ^ 2 * sumN B (fun b => ka b ^ 2) := by
          simp only [sumN_plus, sumN_scale_l]
  calc
    sumN B (fun b =>
        (eta_w * kc_v * rho * delta * kc b +
          eta_f * ((i_sp - f_sp) + gamma * rho * f_s) * ka b) ^ 2)
        = c1 ^ 2 * sumN B (fun b => kc b ^ 2) +
            2 * (c1 * c2) * sumN B (fun b => kc b * ka b) +
            c2 ^ 2 * sumN B (fun b => ka b ^ 2) := hquad c1 c2
    _ = (eta_w * kc_v * rho * delta) ^ 2 * sumN B (fun b => kc b ^ 2) +
          2 * ((eta_w * eta_f) *
            (kc_v * rho * delta * (i_sp - f_sp) +
              gamma * kc_v * (rho ^ 2) * delta * f_s)) *
            sumN B (fun b => kc b * ka b) +
          ((eta_f ^ 2) *
            ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) +
              (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) *
            sumN B (fun b => ka b ^ 2) := by
        simpa only [hcross, heta2]

end V0197Cert
