import DMFTFoundations

noncomputable section

namespace V0184Cert

open DMFTFoundations

theorem v0184_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_pi eta_mu sig_pi : ℝ)
    (k_c rho Delta R_act : ℝ)
    (phi : ℕ → Vec)
    (w w_R w_hat theta_hat_pi theta_hat_mu theta_pi_vec theta_mu_vec : Vec)
    (s s_next : ℕ)
    (phi_s psi_s : Vec)
    (t1 : Vec) (t2 : Vec → Vec) (t3 : Vec → Vec → Vec)
    (G : Vec → Vec → Vec → ℝ) :
    (dirac_eval t1
        (fun y1 =>
          dirac_eval (t2 y1)
            (fun y2 =>
              dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)))
    ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        dot N w_hat (fun j => k_c * rho * Delta * phi_s j)
      + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        dot M theta_hat_pi (fun j => force_pi sig_pi rho Delta R_act * psi_s j)
      + dot M theta_hat_mu (fun j => eta_mu * (theta_pi_vec j - theta_mu_vec j))
      =
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (k_c * rho * Delta * dot N w_hat phi_s)
      + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((rho * Delta * R_act / (sig_pi ^ 2)) * dot M theta_hat_pi psi_s)
      + eta_mu * dot M theta_hat_mu (fun j => theta_pi_vec j - theta_mu_vec j)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hinner : ∀ y1 : Vec,
        dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
        = G y1 (t2 y1) (t3 y1 (t2 y1)) := by
      intro y1
      exact eq06_dirac_embedding_elimination (t2 y1)
        (fun y2 => t3 y1 y2)
        (fun y2 y3 => G y1 y2 y3)
    have hfun :
        (fun y1 : Vec =>
          dirac_eval (t2 y1)
            (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = (fun y1 : Vec => G y1 (t2 y1) (t3 y1 (t2 y1))) := by
      funext y1
      exact hinner y1
    calc
      dirac_eval t1
          (fun y1 =>
            dirac_eval (t2 y1)
              (fun y2 =>
                dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval t1 (fun y1 => G y1 (t2 y1) (t3 y1 (t2 y1))) := by
              rw [hfun]
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hdot_r : ∀ (K : ℕ) (c : ℝ) (u v : Vec),
        dot K u (fun j => c * v j) = c * dot K u v := by
      intro K c u v
      unfold dot
      calc
        sumN K (fun j => u j * (c * v j))
            = sumN K (fun j => c * (u j * v j)) := by
                apply sumN_ext
                intro j hj
                ring
        _ = c * sumN K (fun j => u j * v j) := by
                exact sumN_scale_l K c (fun j => u j * v j)
    have hW :
        dot N w_hat (fun j => k_c * rho * Delta * phi_s j)
          = (k_c * rho * Delta) * dot N w_hat phi_s := by
      exact hdot_r N (k_c * rho * Delta) w_hat phi_s
    have hPi :
        dot M theta_hat_pi (fun j => force_pi sig_pi rho Delta R_act * psi_s j)
          = force_pi sig_pi rho Delta R_act * dot M theta_hat_pi psi_s := by
      exact hdot_r M (force_pi sig_pi rho Delta R_act) theta_hat_pi psi_s
    have hMu :
        dot M theta_hat_mu (fun j => eta_mu * (theta_pi_vec j - theta_mu_vec j))
          = eta_mu * dot M theta_hat_mu (fun j => theta_pi_vec j - theta_mu_vec j) := by
      exact hdot_r M eta_mu theta_hat_mu (fun j => theta_pi_vec j - theta_mu_vec j)
    rw [hW, hPi, hMu]
    change
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
            (k_c * rho * Delta * dot N w_hat phi_s)
          + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            ((rho * Delta * R_act / (sig_pi ^ 2)) * dot M theta_hat_pi psi_s)
          + eta_mu * dot M theta_hat_mu (fun j => theta_pi_vec j - theta_mu_vec j)
        =
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
            (k_c * rho * Delta * dot N w_hat phi_s)
          + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            ((rho * Delta * R_act / (sig_pi ^ 2)) * dot M theta_hat_pi psi_s)
          + eta_mu * dot M theta_hat_mu (fun j => theta_pi_vec j - theta_mu_vec j)
    rfl

end V0184Cert
