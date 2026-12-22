import DMFTFoundations

noncomputable section

namespace V0112Cert

open DMFTFoundations

theorem v0112_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (hsqrtN : Real.sqrt (N : ℝ) ≠ 0)
    (hsqrtM : Real.sqrt (M : ℝ) ≠ 0)
    (hB : (B : ℝ) ≠ 0)
    (gamma sig_pi eta_w eta_pi eta_f b_mu : ℝ)
    (hsig : sig_pi ≠ 0)
    (p : Param4) (w_R : Vec) (phi psi : ℕ → Vec) (s s_next : ℕ)
    (delta_target tau_target rho delta_val r_act i_rew f_next : ℝ) :
    (dirac_eval delta_target
        (fun d =>
          dirac_eval tau_target
            (fun tau => force_pi sig_pi rho d r_act + gamma * tau))
      = force_pi sig_pi rho delta_target r_act + gamma * tau_target) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi p.p4_w s_next - proj_V N phi p.p4_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - p.p4_w j) (phi s) +
            gamma * dot N p.p4_w (phi s_next))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s)) *
        force_pi sig_pi rho delta_val r_act
      = eta_pi * (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s)) *
          rho * delta_val * r_act /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_rew + gamma * rho *
            (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s)) - f_next)
      = eta_f *
          (i_rew + gamma * rho *
            (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s)) - f_next) /
          ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ)
      = eta_w / Real.sqrt (N : ℝ)) ∧
    (sumN B
        (fun _ : ℕ =>
          ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s))) *
            force_pi sig_pi rho delta_val r_act)
      = ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s))) *
          sumN B (fun _ : ℕ => force_pi sig_pi rho delta_val r_act)) ∧
    ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_mu (psi s)) -
        (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_pi (psi s)
      = b_mu + (Real.sqrt (M : ℝ))⁻¹ *
          (dot M p.p4_mu (psi s) - dot M p.p4_pi (psi s))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination delta_target
      (fun _ : ℝ => tau_target)
      (fun d tau => force_pi sig_pi rho d r_act + gamma * tau)
  · exact eq03_v0001_td_residual_decomp N gamma phi p.p4_w w_R s s_next
  · dsimp only [force_pi]
    field_simp [hB, hsqrtM, hsig]
    ring_nf
  · exact div_mul_eq_mul_div eta_f ((B : ℝ) * Real.sqrt (M : ℝ))
      (i_rew + gamma * rho *
        (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s)) - f_next)
  · field_simp [hB, hsqrtN]
    ring_nf
  · exact sumN_scale_l B
      ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M p.p4_aux (psi s)))
      (fun _ : ℕ => force_pi sig_pi rho delta_val r_act)
  · ring

end V0112Cert
