import DMFTFoundations

noncomputable section

namespace V0006Cert

open DMFTFoundations

theorem v0006_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_pi sig_pi sig_mu tau xi rho Delta phi psi : ℝ)
    (i_sp f_sp f_s : ℝ)
    (phiVec : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phiVec w_R s + gamma * proj_V N phiVec w s_next -
        proj_V N phiVec w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phiVec s) +
          gamma * dot N w (phiVec s_next))) ∧
    (i_sp + gamma * rho * f_s - f_sp =
      (i_sp - f_sp) + gamma * rho * f_s) ∧
    (((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta) * phi) =
      ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * rho * Delta * phi)) ∧
    (((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (rho * Delta) *
        ((tau + sig_mu * xi) / sig_pi ^ 2) * psi) =
      ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * rho * Delta *
        ((tau + sig_mu * xi) / sig_pi ^ 2) * psi)) ∧
    ((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
        (rho * Delta * phi) +
        (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          (rho * Delta * (((tau + sig_mu * xi) / sig_pi ^ 2) * psi)) +
        (Real.sqrt (B : ℝ) * 0) * (rho * Delta * (tau + sig_mu * xi)) =
      Real.sqrt (B : ℝ) *
        ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta * phi) +
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (rho * Delta * (((tau + sig_mu * xi) / sig_pi ^ 2) * psi)) +
          0 * (rho * Delta * (tau + sig_mu * xi)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dirac_eval
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phiVec w w_R s s_next
  · ring
  · ring
  · ring
  · ring

end V0006Cert
