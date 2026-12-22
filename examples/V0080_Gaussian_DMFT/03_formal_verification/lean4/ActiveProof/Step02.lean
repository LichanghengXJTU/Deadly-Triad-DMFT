import DMFTFoundations

noncomputable section

namespace V0080Cert

open DMFTFoundations

theorem v0080_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi rho Delta R_act eta_w eta_f sumFw F_eta psi_val b_mu : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu : Vec) (s s_next : ℕ)
    (d1 d2 : ℝ) (F_dirac : ℝ → ℝ → ℝ)
    (sB : ℝ) (hsB : sB ≠ 0) (hBsqrt : sB = Real.sqrt (B : ℝ)) :
    dirac_eval d1 (fun y1 : ℝ => dirac_eval (d2 + y1) (fun y2 : ℝ => F_dirac y1 y2)) =
        F_dirac d1 (d2 + d1) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act) ∧
    ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M theta_mu (psi s)) -
        ((Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi (psi s)) =
      b_mu + (Real.sqrt (M : ℝ))⁻¹ *
        (dot M theta_mu (psi s) - dot M theta_pi (psi s))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumFw =
        ((sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) * sumFw) / sB) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * F_eta * psi_val =
        ((sB * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))) * F_eta * psi_val) / sB) := by
  have hcancel_s : ∀ x : ℝ, (sB * x) / sB = x := by
    intro x
    calc
      (sB * x) / sB = (sB * x) * sB⁻¹ := by rw [div_eq_mul_inv]
      _ = x * (sB * sB⁻¹) := by ring
      _ = x * 1 := by rw [mul_inv_cancel₀ hsB]
      _ = x := by rw [mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination (Y1 := ℝ) (Y2 := ℝ)
      d1 (fun y1 : ℝ => d2 + y1) F_dirac
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    exact div_mul_cancel₀ (rho * Delta * R_act) (pow_ne_zero 2 hsig)
  · ring
  · symm
    rw [mul_assoc]
    exact hcancel_s ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumFw)
  · have hrearr :
        ((sB * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))) * F_eta * psi_val) =
          sB * ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * F_eta * psi_val) := by
      ring
    symm
    rw [hrearr]
    exact hcancel_s ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * F_eta * psi_val)

end V0080Cert
