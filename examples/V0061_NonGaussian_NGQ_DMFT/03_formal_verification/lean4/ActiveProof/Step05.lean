import DMFTFoundations

noncomputable section

namespace V0061Cert

open DMFTFoundations

theorem v0061_ngq_step05_trace_Q_parameters
    (B : ℕ) (sig_pi2 : ℝ) (hsp2 : sig_pi2 ≠ 0)
    (kc ka rho delta Ract : ℕ → ℝ)
    (c1 c2 c3 c4 c5 c6 : ℝ) :
    sumN B (fun b =>
      c1 * ((kc b * rho b * delta b) * (kc b * rho b * delta b)) +
      c2 * ((ka b * rho b * delta b * Ract b / sig_pi2) *
            (ka b * rho b * delta b * Ract b / sig_pi2)) +
      c3 * ((kc b * rho b * delta b) *
            (ka b * rho b * delta b * Ract b / sig_pi2)) +
      c4 * (ka b * ka b) +
      c5 * ((kc b * rho b * delta b) * ka b) +
      c6 * ((ka b * rho b * delta b * Ract b / sig_pi2) * ka b))
    =
    sumN B (fun b =>
      c1 * (kc b ^ 2) * (rho b ^ 2) * (delta b ^ 2) +
      c2 * (ka b ^ 2) * (rho b ^ 2) * (delta b ^ 2) * (Ract b ^ 2) / (sig_pi2 ^ 2) +
      c3 * kc b * ka b * (rho b ^ 2) * (delta b ^ 2) * Ract b / sig_pi2 +
      c4 * (ka b ^ 2) +
      c5 * kc b * ka b * rho b * delta b +
      c6 * (ka b ^ 2) * rho b * delta b * Ract b / sig_pi2) := by
  apply sumN_ext
  intro b hb
  have hsp2_sq : sig_pi2 ^ 2 ≠ 0 := pow_ne_zero 2 hsp2
  have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      1 1 (ka b) sig_pi2 (kc b) (ka b) (rho b) (delta b) (Ract b) 1 0 0 0 hsp2
  dsimp only at h38
  have hw_eta := h38.2.1
  simp only [one_mul, mul_one, zero_mul, mul_zero, sub_zero, add_zero] at hw_eta
  rw [hw_eta]
  field_simp [hsp2, hsp2_sq]
  ring

end V0061Cert
