import DMFTFoundations

noncomputable section

namespace V0048Cert

open DMFTFoundations

def step02_dirac_residue_eval
    (N : ℕ)
    (w w_next : Vec)
    (phi : ℕ → Vec)
    (s : ℕ)
    (theta_pi_n theta_pi_next theta_mu_n theta_mu_next Delta_target tau_target : ℝ) : ℝ :=
  dirac_eval w_next
    (fun w' =>
      dirac_eval theta_pi_next
        (fun thpi =>
          dirac_eval theta_mu_next
            (fun thmu =>
              dirac_eval Delta_target
                (fun dlt =>
                  dirac_eval tau_target
                    (fun tau =>
                      dot N (fun j => w' j - w j) (phi s)
                        + (thpi - theta_pi_n)
                        + (thmu - theta_mu_n)
                        + dlt - tau)))))

theorem v0048_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma : ℝ)
    (w w_next w_R : Vec)
    (phi : ℕ → Vec)
    (s s_next : ℕ)
    (theta_pi_n theta_pi_next theta_mu_n theta_mu_next : ℝ)
    (Delta_target tau_target : ℝ)
    (eta_w eta_pi sig_pi rho Delta R_act k_c k_a q_w q_pi : ℝ) :
    step02_dirac_residue_eval N w w_next phi s
        theta_pi_n theta_pi_next theta_mu_n theta_mu_next Delta_target tau_target
      = dot N (fun j => w_next j - w j) (phi s)
        + (theta_pi_next - theta_pi_n)
        + (theta_mu_next - theta_mu_n)
        + Delta_target - tau_target
    ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s)
          + gamma * dot N w (phi s_next))
    ∧
    (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
        * (k_c * rho * Delta * q_w)
      = eta_w * (k_c * rho * Delta * q_w)
        / ((B : ℝ) * Real.sqrt (N : ℝ))
    ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
        * (k_a * rho * Delta * (R_act / sig_pi ^ 2) * q_pi))
      = (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
        * ((k_a * rho * Delta * R_act * q_pi) / sig_pi ^ 2)
    ∧
    force_pi sig_pi rho Delta R_act
      = (1 / sig_pi ^ 2) * (rho * Delta * R_act) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold step02_dirac_residue_eval
    simp only [dirac_eval]
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · simp only [div_eq_mul_inv]
    ring
  · simp only [div_eq_mul_inv]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv]
    ring

end V0048Cert
