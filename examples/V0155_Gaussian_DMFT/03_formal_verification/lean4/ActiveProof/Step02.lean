import DMFTFoundations

noncomputable section

namespace V0155Cert

open DMFTFoundations

theorem v0155_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi sig_mu eta_w eta_pi eta_mu rho Delta kc ka theta_pi theta_mu tau xi phi_s psi_s R_act : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (F_batch : ℕ → ℝ)
    (t1 : ℕ) (t2 : ℕ → ℝ) (t3 : ℝ → ℕ)
    (H : ℕ → ℝ → ℕ → ℝ)
    (hR_act : R_act = tau + sig_mu * xi) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => dirac_eval (t3 y2) (fun y3 => H y1 y2 y3)))
      = H t1 (t2 t1) (t3 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (sumN B (fun b => ((eta_w / (B * Real.sqrt (N : ℝ))) * kc * (rho * Delta * phi_s)) * F_batch b)
      = ((eta_w / (B * Real.sqrt (N : ℝ))) * kc * (rho * Delta * phi_s)) * sumN B F_batch) ∧
    ((eta_pi / (B * Real.sqrt (M : ℝ))) * ka * force_pi sig_pi rho Delta R_act * psi_s
      = (eta_pi / (B * Real.sqrt (M : ℝ))) * ka * (rho * Delta * R_act / sig_pi ^ 2) * psi_s) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * (tau + sig_mu * xi) / sig_pi ^ 2) ∧
    (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu) := by
  constructor
  · calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => H y1 y2 y3)))
          = dirac_eval (t2 t1) (fun y2 =>
              dirac_eval (t3 y2) (fun y3 => H t1 y2 y3)) := by
              exact eq06_dirac_embedding_elimination t1 t2
                (fun y1 y2 => dirac_eval (t3 y2) (fun y3 => H y1 y2 y3))
      _ = dirac_eval (t3 (t2 t1)) (fun y3 => H t1 (t2 t1) y3) := by
              exact eq06_dirac_embedding_elimination (t2 t1) t3
                (fun y2 y3 => H t1 y2 y3)
      _ = H t1 (t2 t1) (t3 (t2 t1)) := rfl
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · exact sumN_scale_l B ((eta_w / (B * Real.sqrt (N : ℝ))) * kc * (rho * Delta * phi_s)) F_batch
  constructor
  · simp [force_pi]
  constructor
  · simp [force_pi, hR_act]
  · ring

end V0155Cert
