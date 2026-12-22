import DMFTFoundations

noncomputable section

namespace V0106Cert
open DMFTFoundations

theorem v0106_ngq_step05_trace_Q_parameters
    (B : ℕ) (sig_pi2 gamma : ℝ) (hsp2 : sig_pi2 ≠ 0)
    (kc ka rho delta R_act i_sp f_s f_sp : ℕ → ℝ) :
    sumN B (fun b =>
      (kc b * rho b * delta b) * (kc b * rho b * delta b)
      + ((1 / sig_pi2) * ka b * rho b * delta b * R_act b) *
          ((1 / sig_pi2) * ka b * rho b * delta b * R_act b)
      + (kc b * rho b * delta b) *
          ((1 / sig_pi2) * ka b * rho b * delta b * R_act b)
      + ((i_sp b - f_sp b) + gamma * rho b * f_s b) ^ 2
      + (kc b * rho b * delta b) *
          ((i_sp b - f_sp b) + gamma * rho b * f_s b)
      + ((1 / sig_pi2) * ka b * rho b * delta b * R_act b) *
          ((i_sp b - f_sp b) + gamma * rho b * f_s b))
    =
    sumN B (fun b =>
      (kc b * kc b) * ((rho b * delta b) * (rho b * delta b))
      + (ka b * ka b) *
          (((1 / sig_pi2) * rho b * delta b * R_act b) *
           ((1 / sig_pi2) * rho b * delta b * R_act b))
      + (kc b * ka b) *
          ((rho b * delta b) *
           ((1 / sig_pi2) * rho b * delta b * R_act b))
      + ((i_sp b - f_sp b) ^ 2 +
          2 * gamma * rho b * f_s b * (i_sp b - f_sp b) +
          gamma ^ 2 * (rho b) ^ 2 * (f_s b) ^ 2)
      + (kc b * rho b * delta b * (i_sp b - f_sp b) +
          gamma * kc b * (rho b) ^ 2 * delta b * f_s b)
      + ((1 / sig_pi2) *
          (ka b * rho b * delta b * R_act b * (i_sp b - f_sp b) +
           gamma * ka b * (rho b) ^ 2 * delta b * R_act b * f_s b))) := by
  apply sumN_ext
  intro b hb
  dsimp only
  have h38 := eq38_learned_4sector_coupled_second_moment_expansion
    1 1 1 sig_pi2 (kc b) (ka b) (rho b) (delta b) (R_act b)
    (i_sp b) (f_s b) (f_sp b) gamma hsp2
  dsimp only at h38
  rcases h38 with ⟨hη2, hwη, hπη⟩
  have hη2' :
      ((i_sp b - f_sp b) + gamma * rho b * f_s b) ^ 2 =
        (i_sp b - f_sp b) ^ 2 +
          2 * gamma * rho b * f_s b * (i_sp b - f_sp b) +
          gamma ^ 2 * (rho b) ^ 2 * (f_s b) ^ 2 := by
    simpa only [one_mul, one_pow] using hη2
  have hwη' :
      (kc b * rho b * delta b) *
          ((i_sp b - f_sp b) + gamma * rho b * f_s b) =
        kc b * rho b * delta b * (i_sp b - f_sp b) +
          gamma * kc b * (rho b) ^ 2 * delta b * f_s b := by
    simpa only [one_mul, one_pow] using hwη
  have hπη' :
      ((1 / sig_pi2) * ka b * rho b * delta b * R_act b) *
          ((i_sp b - f_sp b) + gamma * rho b * f_s b) =
        (1 / sig_pi2) *
          (ka b * rho b * delta b * R_act b * (i_sp b - f_sp b) +
           gamma * ka b * (rho b) ^ 2 * delta b * R_act b * f_s b) := by
    simpa only [one_mul, one_pow] using hπη
  rw [hη2', hwη', hπη']
  ring

end V0106Cert
