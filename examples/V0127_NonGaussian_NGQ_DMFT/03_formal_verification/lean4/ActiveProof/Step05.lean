import DMFTFoundations

noncomputable section

namespace V0127Cert

open DMFTFoundations

theorem v0127_ngq_step05_trace_Q_parameters
    (B : ℕ) (sig_pi2 gamma : ℝ) (hsp2 : sig_pi2 ≠ 0)
    (eta_w eta_pi eta_f kc ka rho delta R_act i_sp f_s f_sp : ℕ → ℝ) :
    sumN B (fun b =>
      (kc b * (eta_w b * rho b * delta b)
        + ka b * ((eta_pi b / sig_pi2) * rho b * delta b * R_act b)
        + eta_f b * ((i_sp b - f_sp b) + gamma * rho b * f_s b)) ^ 2) =
      sumN B (fun b => (kc b) ^ 2 * (eta_w b * rho b * delta b) ^ 2)
      + sumN B (fun b => (ka b) ^ 2 * ((eta_pi b / sig_pi2) * rho b * delta b * R_act b) ^ 2)
      + sumN B (fun b =>
          (eta_f b) ^ 2 * ((i_sp b - f_sp b) ^ 2
            + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
            + (gamma ^ 2) * (rho b) ^ 2 * (f_s b) ^ 2))
      + 2 * sumN B (fun b =>
          (kc b * ka b) * ((eta_w b * rho b * delta b) *
            ((eta_pi b / sig_pi2) * rho b * delta b * R_act b)))
      + 2 * sumN B (fun b =>
          (eta_w b * eta_f b) * (kc b * rho b * delta b * (i_sp b - f_sp b)
            + gamma * kc b * (rho b) ^ 2 * delta b * f_s b))
      + 2 * sumN B (fun b =>
          (eta_pi b * eta_f b / sig_pi2) * (ka b * rho b * delta b * R_act b * (i_sp b - f_sp b)
            + gamma * ka b * (rho b) ^ 2 * delta b * R_act b * f_s b)) := by
  trans sumN B (fun b =>
      (kc b) ^ 2 * (eta_w b * rho b * delta b) ^ 2
      + (ka b) ^ 2 * ((eta_pi b / sig_pi2) * rho b * delta b * R_act b) ^ 2
      + (eta_f b) ^ 2 * ((i_sp b - f_sp b) ^ 2
          + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
          + (gamma ^ 2) * (rho b) ^ 2 * (f_s b) ^ 2)
      + 2 * ((kc b * ka b) * ((eta_w b * rho b * delta b) *
          ((eta_pi b / sig_pi2) * rho b * delta b * R_act b)))
      + 2 * ((eta_w b * eta_f b) * (kc b * rho b * delta b * (i_sp b - f_sp b)
          + gamma * kc b * (rho b) ^ 2 * delta b * f_s b))
      + 2 * ((eta_pi b * eta_f b / sig_pi2) * (ka b * rho b * delta b * R_act b * (i_sp b - f_sp b)
          + gamma * ka b * (rho b) ^ 2 * delta b * R_act b * f_s b)))
  · apply sumN_ext
    intro b hb
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      (eta_w b) (eta_pi b) (eta_f b) sig_pi2 (kc b) (ka b)
      (rho b) (delta b) (R_act b) (i_sp b) (f_s b) (f_sp b) gamma hsp2
    dsimp only at h38
    rcases h38 with ⟨h_he, h_whe, h_phe⟩
    rw [← h_he, ← h_whe, ← h_phe]
    field_simp [hsp2]
    ring
  · simp only [sumN_plus, sumN_scale_l]

end V0127Cert
