import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

def Step05_Teta (eta_f gamma : ℝ) (rho f_s f_sp i_sp : ℕ → ℝ) (b : ℕ) : ℝ :=
  eta_f * ((i_sp b - f_sp b) + gamma * rho b * f_s b)

theorem v0040_ngq_step05_trace_Q_parameters
    (N M B : ℕ) (kc ka kf eta_f gamma sig_pi2 : ℝ)
    (Tw Tpi Tmu rho f_s f_sp i_sp : ℕ → ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    sumN B (fun b =>
      (kc * Tw b) * (kc * Tw b)
      + (ka * Tpi b) * (ka * Tpi b)
      + (kc * Tw b) * (ka * Tpi b)
      + (kc * Tw b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
      + (ka * Tpi b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
      + (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
      + Tmu b * Tmu b)
    = (kc ^ 2) * sumN B (fun b => Tw b * Tw b)
      + (ka ^ 2) * sumN B (fun b => Tpi b * Tpi b)
      + (kc * ka) * sumN B (fun b => Tw b * Tpi b)
      + (kc * kf) * sumN B (fun b => Tw b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
      + (ka * kf) * sumN B (fun b => Tpi b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
      + ((kf ^ 2) * (eta_f ^ 2)) * sumN B (fun b =>
          (i_sp b - f_sp b) ^ 2
          + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
          + (gamma ^ 2) * ((rho b) ^ 2) * ((f_s b) ^ 2))
      + sumN B (fun b => Tmu b * Tmu b) := by
  have hPointEta : ∀ b : ℕ,
      (Step05_Teta eta_f gamma rho f_s f_sp i_sp b) ^ 2 =
        (eta_f ^ 2) * ((i_sp b - f_sp b) ^ 2
          + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
          + (gamma ^ 2) * ((rho b) ^ 2) * ((f_s b) ^ 2)) := by
    intro b
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      (0 : ℝ) (0 : ℝ) eta_f sig_pi2 (0 : ℝ) (0 : ℝ)
      (rho b) (0 : ℝ) (0 : ℝ) (i_sp b) (f_s b) (f_sp b) gamma hsp2
    dsimp only at h38
    simpa [Step05_Teta] using h38.1

  have hEtaSum :
      sumN B (fun b =>
        Step05_Teta eta_f gamma rho f_s f_sp i_sp b
          * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
      = (eta_f ^ 2) * sumN B (fun b =>
          (i_sp b - f_sp b) ^ 2
          + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
          + (gamma ^ 2) * ((rho b) ^ 2) * ((f_s b) ^ 2)) := by
    calc
      sumN B (fun b =>
        Step05_Teta eta_f gamma rho f_s f_sp i_sp b
          * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
          = sumN B (fun b =>
              (Step05_Teta eta_f gamma rho f_s f_sp i_sp b) ^ 2) := by
            apply sumN_ext
            intro b hb
            ring
      _ = sumN B (fun b =>
            (eta_f ^ 2) * ((i_sp b - f_sp b) ^ 2
              + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
              + (gamma ^ 2) * ((rho b) ^ 2) * ((f_s b) ^ 2))) := by
            apply sumN_ext
            intro b hb
            exact hPointEta b
      _ = (eta_f ^ 2) * sumN B (fun b =>
            (i_sp b - f_sp b) ^ 2
            + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
            + (gamma ^ 2) * ((rho b) ^ 2) * ((f_s b) ^ 2)) := by
            rw [sumN_scale_l]

  have hFactor :
      sumN B (fun b =>
        (kc * Tw b) * (kc * Tw b)
        + (ka * Tpi b) * (ka * Tpi b)
        + (kc * Tw b) * (ka * Tpi b)
        + (kc * Tw b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + (ka * Tpi b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + Tmu b * Tmu b)
      = (kc ^ 2) * sumN B (fun b => Tw b * Tw b)
        + (ka ^ 2) * sumN B (fun b => Tpi b * Tpi b)
        + (kc * ka) * sumN B (fun b => Tw b * Tpi b)
        + (kc * kf) * sumN B (fun b => Tw b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + (ka * kf) * sumN B (fun b => Tpi b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + (kf ^ 2) * sumN B (fun b =>
            Step05_Teta eta_f gamma rho f_s f_sp i_sp b
              * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + sumN B (fun b => Tmu b * Tmu b) := by
    calc
      sumN B (fun b =>
        (kc * Tw b) * (kc * Tw b)
        + (ka * Tpi b) * (ka * Tpi b)
        + (kc * Tw b) * (ka * Tpi b)
        + (kc * Tw b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + (ka * Tpi b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b) * (kf * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
        + Tmu b * Tmu b)
          = sumN B (fun b =>
              (kc ^ 2) * (Tw b * Tw b)
              + (ka ^ 2) * (Tpi b * Tpi b)
              + (kc * ka) * (Tw b * Tpi b)
              + (kc * kf) * (Tw b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
              + (ka * kf) * (Tpi b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
              + (kf ^ 2) * (Step05_Teta eta_f gamma rho f_s f_sp i_sp b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
              + Tmu b * Tmu b) := by
            apply sumN_ext
            intro b hb
            ring
      _ = (kc ^ 2) * sumN B (fun b => Tw b * Tw b)
          + (ka ^ 2) * sumN B (fun b => Tpi b * Tpi b)
          + (kc * ka) * sumN B (fun b => Tw b * Tpi b)
          + (kc * kf) * sumN B (fun b => Tw b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
          + (ka * kf) * sumN B (fun b => Tpi b * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
          + (kf ^ 2) * sumN B (fun b =>
              Step05_Teta eta_f gamma rho f_s f_sp i_sp b
                * Step05_Teta eta_f gamma rho f_s f_sp i_sp b)
          + sumN B (fun b => Tmu b * Tmu b) := by
            simp only [sumN_plus, sumN_scale_l]

  rw [hFactor, hEtaSum]
  ring

end V0040Cert
