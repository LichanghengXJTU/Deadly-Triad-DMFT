import DMFTFoundations

noncomputable section

namespace V0104Cert

open DMFTFoundations

theorem v0104_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi gamma x_s eta_pi eta_f i_s rho_s : ℝ)
    (w w_R : Vec)
    (phi psi : ℕ → Vec)
    (eta : Vec)
    (s s_next : ℕ)
    (rho_b Delta_b R_b : ℕ → ℝ)
    (X0 X1 : Param4)
    (G : Param4 → Param4 → ℝ) :
    (dirac_eval X0 (fun x => dirac_eval X1 (fun y => G x y)) = G X0 X1) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (sumN B (fun b =>
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (1 + x_s / 2) *
          (rho_b b * Delta_b b * R_b b / sig_pi ^ 2)) =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (1 + x_s / 2) *
        sumN B (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b))) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_s + gamma * rho_s *
            (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta (psi s)) -
          (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta (psi s_next))) =
      (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * i_s +
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * gamma * rho_s *
            (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta (psi s)) -
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta (psi s_next))) := by
  constructor
  · exact eq06_dirac_embedding_elimination X0 (fun _ : Param4 => X1) G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · dsimp only [force_pi]
    exact sumN_scale_l B
      ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (1 + x_s / 2))
      (fun b => rho_b b * Delta_b b * R_b b / sig_pi ^ 2)
  · ring

end V0104Cert
