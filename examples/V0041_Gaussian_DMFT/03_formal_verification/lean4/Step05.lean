import DMFTFoundations

noncomputable section

namespace V0041Cert

open DMFTFoundations

theorem v0041_step05_grouped_order_parameters
    (N M B : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (kc ka Gw Gpi : ℕ → ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : ℝ)
    (hsp2 : sig_pi2 ≠ 0) :
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (-(1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
      + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w - (cw * Fw) * ytau * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi - (cpi * Fpi) * ytau * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu - (cmu * Fmu) * ytau * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
      + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
         - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)
    ∧ sumN B (fun b => (kc b * Gw b) ^ 2) = sumN B (fun b => kc b ^ 2 * Gw b ^ 2)
    ∧ sumN B (fun b => (ka b * Gpi b) ^ 2) = sumN B (fun b => ka b ^ 2 * Gpi b ^ 2)
    ∧ ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2 =
         (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2)))
    ∧ ((eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
         (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s))
    ∧ (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
         (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) := by
  constructor
  · exact eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
  · constructor
    · refine sumN_ext B (fun b => (kc b * Gw b) ^ 2) (fun b => kc b ^ 2 * Gw b ^ 2) ?_
      intro i hi
      ring
    · constructor
      · refine sumN_ext B (fun b => (ka b * Gpi b) ^ 2) (fun b => ka b ^ 2 * Gpi b ^ 2) ?_
        intro i hi
        ring
      · constructor
        · have h38 := eq38_learned_4sector_coupled_second_moment_expansion
            eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
          have h38' : ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2 =
                        (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
                       ((eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
                        (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
                       (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
                        (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) := by
            simpa using h38
          rcases h38' with ⟨h1, _, _⟩
          exact h1
        · constructor
          · have h38 := eq38_learned_4sector_coupled_second_moment_expansion
              eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
            have h38' : ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2 =
                          (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
                         ((eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
                          (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
                         (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
                          (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) := by
              simpa using h38
            rcases h38' with ⟨_, h2, _⟩
            exact h2
          · have h38 := eq38_learned_4sector_coupled_second_moment_expansion
              eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma hsp2
            have h38' : ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2 =
                          (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
                         ((eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
                          (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
                         (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
                          (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)) := by
              simpa using h38
            rcases h38' with ⟨_, _, h3⟩
            exact h3

end V0041Cert
