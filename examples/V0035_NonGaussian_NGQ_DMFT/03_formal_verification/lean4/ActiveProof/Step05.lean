import DMFTFoundations

noncomputable section
namespace V0035Cert
open DMFTFoundations

theorem v0035_ngq_step05_trace_Q_parameters
    (B : ℕ) (hB : 0 < B) (sig_pi2 : ℝ) (hsig : sig_pi2 ≠ 0)
    (kc ka rho Delta Ract : ℕ → ℝ) :
    let amplw : ℕ → ℝ := fun b => kc b * rho b * Delta b
    let amplpi : ℕ → ℝ := fun b => (1 / sig_pi2) * ka b * rho b * Delta b * Ract b
    let Qww_group : ℝ := (1 / (B : ℝ)) * sumN B (fun b => (kc b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)
    let Qpi_group : ℝ := (1 / (B : ℝ)) * sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Ract b) ^ 2 / (sig_pi2) ^ 2)
    let Qwpi_group : ℝ := (1 / (B : ℝ)) * sumN B (fun b => kc b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * Ract b / sig_pi2)
    let Qww_amp : ℝ := (1 / (B : ℝ)) * sumN B (fun b => (amplw b) ^ 2)
    let Qpi_amp : ℝ := (1 / (B : ℝ)) * sumN B (fun b => (amplpi b) ^ 2)
    let Qwpi_amp : ℝ := (1 / (B : ℝ)) * sumN B (fun b => amplw b * amplpi b)
    Qww_group = Qww_amp ∧ Qpi_group = Qpi_amp ∧ Qwpi_group = Qwpi_amp := by
  dsimp only
  constructor
  · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro b _hb
    ring
  · constructor
    · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
      apply sumN_ext
      intro b _hb
      have h38all := eq38_learned_4sector_coupled_second_moment_expansion
        (1 : ℝ) (1 : ℝ) (1 : ℝ) sig_pi2 (kc b) (ka b) (rho b) (Delta b) (Ract b)
        (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) hsig
      have hsig2 : sig_pi2 ^ 2 ≠ 0 := pow_ne_zero 2 hsig
      field_simp [hsig, hsig2]
      ring
    · apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
      apply sumN_ext
      intro b _hb
      field_simp [hsig]
      ring

end V0035Cert
