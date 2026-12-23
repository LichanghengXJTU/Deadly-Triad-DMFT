import DMFTFoundations

noncomputable section

namespace V0230Cert

open DMFTFoundations

theorem v0230_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_w eta_pi sig_pi2 : ℝ) (hSig : sig_pi2 ≠ 0)
    (kc ka rho Delta R : ℕ → ℝ) :
    let cw : ℕ → ℝ := fun b => eta_w * rho b * Delta b
    let cpi : ℕ → ℝ := fun b => eta_pi * rho b * Delta b * R b / sig_pi2
    (sumN B (fun b => (kc b * cw b) * (kc b * cw b))
      = sumN B (fun b => (kc b ^ 2) * (cw b ^ 2))) ∧
    (sumN B (fun b => (ka b * cpi b) * (ka b * cpi b))
      = sumN B (fun b => (ka b ^ 2) * (cpi b ^ 2))) ∧
    (sumN B (fun b => (kc b * cw b) * (ka b * cpi b))
      = sumN B (fun b => kc b * ka b * cw b * cpi b)) := by
  have _h38 := eq38_learned_4sector_coupled_second_moment_expansion
    eta_w eta_pi 0 sig_pi2 1 1 0 1 0 0 0 0 0 hSig
  dsimp only
  constructor
  · apply sumN_ext
    intro b hb
    ring
  · constructor
    · apply sumN_ext
      intro b hb
      ring
    · apply sumN_ext
      intro b hb
      ring

end V0230Cert
