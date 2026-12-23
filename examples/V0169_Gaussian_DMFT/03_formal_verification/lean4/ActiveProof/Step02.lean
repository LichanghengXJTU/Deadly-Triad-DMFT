import DMFTFoundations

noncomputable section

namespace V0169Cert

open DMFTFoundations

def Step02_cw (B : ℕ) (eta_w : ℝ) (N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (B : ℕ) (eta_pi : ℝ) (M : ℕ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (B : ℕ) (eta_f : ℝ) (M : ℕ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

theorem v0169_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_pi eta_f sig_pi sig_mu eta_mu : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (rho Delta feta feta_next iwire tau xi phi_s psi_s psi_next : ℕ → ℝ) :
    (dirac_eval s (fun y1 => dirac_eval s_next (fun y2 =>
        proj_V N phi w_R y1 + gamma * proj_V N phi w y2)) =
      proj_V N phi w_R s + gamma * proj_V N phi w s_next) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (sumN B (fun b =>
        Step02_cw B eta_w N * (feta b * rho b * Delta b * phi_s b)) =
      Step02_cw B eta_w N *
        sumN B (fun b => feta b * rho b * Delta b * phi_s b)) ∧
    (sumN B (fun b =>
        Step02_cpi B eta_pi M *
          (force_pi sig_pi (rho b) (Delta b) (tau b + sig_mu * xi b) * psi_s b)) =
      Step02_cpi B eta_pi M *
        sumN B (fun b =>
          force_pi sig_pi (rho b) (Delta b) (tau b + sig_mu * xi b) * psi_s b)) ∧
    (sumN B (fun b =>
        Step02_ceta B eta_f M *
          ((iwire b + gamma * rho b * feta b - feta_next b) * psi_next b)) =
      Step02_ceta B eta_f M *
        sumN B (fun b =>
          (iwire b + gamma * rho b * feta b - feta_next b) * psi_next b)) ∧
    (dot M (fun j => eta_mu * (theta_pi j - theta_mu j)) (psi s) =
      eta_mu * dot M (fun j => theta_pi j - theta_mu j) (psi s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination s (fun _ : ℕ => s_next)
      (fun y1 y2 => proj_V N phi w_R y1 + gamma * proj_V N phi w y2)
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact sumN_scale_l B (Step02_cw B eta_w N)
      (fun b => feta b * rho b * Delta b * phi_s b)
  · exact sumN_scale_l B (Step02_cpi B eta_pi M)
      (fun b => force_pi sig_pi (rho b) (Delta b) (tau b + sig_mu * xi b) * psi_s b)
  · exact sumN_scale_l B (Step02_ceta B eta_f M)
      (fun b => (iwire b + gamma * rho b * feta b - feta_next b) * psi_next b)
  · exact dot_scale_l M eta_mu (fun j => theta_pi j - theta_mu j) (psi s)

end V0169Cert

end
