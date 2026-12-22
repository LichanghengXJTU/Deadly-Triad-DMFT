import DMFTFoundations

noncomputable section

namespace V0011Cert

open DMFTFoundations

theorem v0011_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ)
    (gamma eta_w eta_pi eta_mu sig_pi sig_mu rho Delta R_act phi psi fstar : ℝ)
    (phiVec : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (k_b rho_b Delta_b phi_b : ℕ → ℝ)
    (a m_pi tau xi : ℝ)
    (ha : a = m_pi + tau + sig_mu * xi)
    (h_eta_mu : eta_mu = 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phiVec w_R s + gamma * proj_V N phiVec w s_next - proj_V N phiVec w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phiVec s) + gamma * dot N w (phiVec s_next))) ∧
    ((eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) * (fstar * rho * Delta * phi) =
      eta_w * (fstar * rho * Delta * phi) * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) ∧
    ((eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) * fstar *
        force_pi sig_pi rho Delta R_act * psi =
      eta_pi * fstar * force_pi sig_pi rho Delta R_act * psi *
        ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / sig_pi ^ 2) ∧
    (sumN B (fun b =>
        (eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) *
          (k_b b * rho_b b * Delta_b b * phi_b b)) =
      (eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) *
        sumN B (fun b => k_b b * rho_b b * Delta_b b * phi_b b)) ∧
    (a - m_pi = tau + sig_mu * xi) ∧
    ((eta_mu * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) *
        (fstar * rho * Delta * phi) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))]
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phiVec w w_R s s_next
  · ring
  · ring
  · unfold force_pi
    rfl
  · exact sumN_scale_l B (eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹)
      (fun b => k_b b * rho_b b * Delta_b b * phi_b b)
  · rw [ha]
    ring
  · rw [h_eta_mu]
    ring

end V0011Cert
