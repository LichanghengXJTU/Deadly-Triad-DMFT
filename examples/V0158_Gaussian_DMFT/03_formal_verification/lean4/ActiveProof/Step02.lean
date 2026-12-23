import DMFTFoundations

noncomputable section

namespace V0158Cert

open DMFTFoundations

theorem v0158_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu eta : Vec)
    (s s_next : ℕ)
    (rho Delta R_act i_f f_eta_s f_eta_next : ℝ)
    (rho_b Delta_b R_b : ℕ → ℝ) :
    (dirac_eval (⟨w, theta_pi, theta_mu, eta⟩ : Param4)
      (fun p =>
        dirac_eval (proj_V N phi p.p4_w s_next) (fun tw =>
          dirac_eval (proj_V N phi p.p4_pi s) (fun tpi =>
            dirac_eval (proj_V M psi p.p4_mu s) (fun tmu =>
              dirac_eval (proj_V M psi p.p4_aux s) (fun teta =>
                dirac_eval R_act (fun rv =>
                  tw + tpi + tmu + teta +
                    force_pi sig_pi rho Delta rv))))))
      = proj_V N phi w s_next + proj_V N phi theta_pi s +
          proj_V M psi theta_mu s + proj_V M psi eta s +
          force_pi sig_pi rho Delta R_act) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (sumN B (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) =
      (1 / sig_pi ^ 2) * sumN B (fun b => rho_b b * Delta_b b * R_b b)) ∧
    (dot M (fun j => (i_f + gamma * rho * f_eta_s - f_eta_next) * eta j)
        (psi s_next) =
      (i_f + gamma * rho * f_eta_s - f_eta_next) *
        dot M eta (psi s_next)) ∧
    (f_eta_s - 1 =
      proj_V M psi eta s +
        (f_eta_s - 1 - proj_V M psi eta s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [dirac_eval]
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hfun :
        (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) =
          (fun b => (1 / sig_pi ^ 2) *
            (rho_b b * Delta_b b * R_b b)) := by
      funext b
      unfold force_pi
      ring
    rw [hfun]
    exact sumN_scale_l B (1 / sig_pi ^ 2)
      (fun b => rho_b b * Delta_b b * R_b b)
  · exact dot_scale_l M (i_f + gamma * rho * f_eta_s - f_eta_next)
      eta (psi s_next)
  · ring

end V0158Cert
