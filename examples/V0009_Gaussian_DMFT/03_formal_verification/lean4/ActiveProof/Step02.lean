import DMFTFoundations

noncomputable section

namespace V0009Cert

open DMFTFoundations

theorem v0009_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_pi rho rho1 rho2 delta1 delta2 phi1 phi2 : ℝ)
    (R1 R2 sigpi_sq psi1 psi2 kc ka : ℝ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (t3 : ℝ → ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (i_sp f_s f_sp : ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (((eta_w * (((B : ℝ) * Real.sqrt (N : ℝ))⁻¹)) *
        (kc * (rho1 * delta1 * phi1 + rho2 * delta2 * phi2))) =
      (eta_w * kc * (rho1 * delta1 * phi1 + rho2 * delta2 * phi2)) *
        (((B : ℝ) * Real.sqrt (N : ℝ))⁻¹)) ∧
    (((eta_pi * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)) *
        (ka * (rho1 * delta1 * (R1 * (sigpi_sq)⁻¹) * psi1 +
               rho2 * delta2 * (R2 * (sigpi_sq)⁻¹) * psi2))) =
      (eta_pi * ka * (rho1 * delta1 * (R1 * (sigpi_sq)⁻¹) * psi1 +
                      rho2 * delta2 * (R2 * (sigpi_sq)⁻¹) * psi2)) *
        (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · ring
  · ring
  · ring

end V0009Cert
