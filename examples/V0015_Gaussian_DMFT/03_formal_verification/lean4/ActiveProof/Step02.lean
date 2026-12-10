import DMFTFoundations

noncomputable section

namespace V0015Cert
open DMFTFoundations

theorem v0015_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma rho f_s f_sp i_sp eta_w eta_pi eta_eta Delta R phi_scalar psi_scalar : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (hB : (B : ℝ) ≠ 0) (hBsqrt : Real.sqrt (B : ℝ) ≠ 0)
    (hNsqrt : Real.sqrt (N : ℝ) ≠ 0) (hMsqrt : Real.sqrt (M : ℝ) ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((i_sp + gamma * rho * f_s - f_sp) = (i_sp - f_sp) + gamma * rho * f_s) ∧
    ((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (f_s * rho * Delta * phi_scalar)) / Real.sqrt (B : ℝ)
      = (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (f_s * rho * Delta * phi_scalar)) ∧
    ((Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (f_sp * rho * Delta * R * psi_scalar)) / Real.sqrt (B : ℝ)
      = (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (f_sp * rho * Delta * R * psi_scalar)) ∧
    (((i_sp + gamma * rho * f_s - f_sp) * Real.sqrt (B : ℝ) *
        (eta_eta / ((B : ℝ) * Real.sqrt (M : ℝ))) * psi_scalar) / Real.sqrt (B : ℝ)
      = (((i_sp - f_sp) + gamma * rho * f_s) *
        (eta_eta / ((B : ℝ) * Real.sqrt (M : ℝ))) * psi_scalar)) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  constructor
  · field_simp [hB, hBsqrt, hNsqrt]
    ring
  constructor
  · field_simp [hB, hBsqrt, hMsqrt]
    ring
  · field_simp [hB, hBsqrt, hMsqrt]
    ring

end V0015Cert
