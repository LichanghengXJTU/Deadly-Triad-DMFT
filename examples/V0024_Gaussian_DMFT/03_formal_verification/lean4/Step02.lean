import DMFTFoundations

noncomputable section

namespace V0024Cert

open DMFTFoundations

theorem v0024_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (sig_pi eta_w eta_pi gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act k_a psi : ℝ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (hsig : sig_pi ≠ 0)
    (hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0)
    (hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (k_a * force_pi sig_pi rho Delta R_act * psi * sig_pi ^ 2 =
      k_a * rho * Delta * R_act * psi) ∧
    ((B : ℝ) * Real.sqrt (N : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) = eta_w) ∧
    ((B : ℝ) * Real.sqrt (M : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) = eta_pi) := by
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · calc
      k_a * force_pi sig_pi rho Delta R_act * psi * sig_pi ^ 2
          = k_a * (rho * Delta * R_act / (sig_pi ^ 2)) * psi * sig_pi ^ 2 := by rw [force_pi]
      _ = k_a * ((rho * Delta * R_act) * (sig_pi ^ 2)⁻¹) * psi * sig_pi ^ 2 := by rw [div_eq_mul_inv]
      _ = k_a * (rho * Delta * R_act) * psi * ((sig_pi ^ 2)⁻¹ * sig_pi ^ 2) := by ring
      _ = k_a * (rho * Delta * R_act) * psi * 1 := by rw [inv_mul_cancel₀ hsig2]
      _ = k_a * rho * Delta * R_act * psi := by ring
  · calc
      (B : ℝ) * Real.sqrt (N : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
          = (B : ℝ) * Real.sqrt (N : ℝ) * (eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) := by rw [div_eq_mul_inv]
      _ = ((B : ℝ) * Real.sqrt (N : ℝ)) * (((B : ℝ) * Real.sqrt (N : ℝ))⁻¹ * eta_w) := by ring
      _ = (((B : ℝ) * Real.sqrt (N : ℝ)) * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) * eta_w := by ring
      _ = 1 * eta_w := by rw [mul_inv_cancel₀ hBN]
      _ = eta_w := by ring
  · calc
      (B : ℝ) * Real.sqrt (M : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
          = (B : ℝ) * Real.sqrt (M : ℝ) * (eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) := by rw [div_eq_mul_inv]
      _ = ((B : ℝ) * Real.sqrt (M : ℝ)) * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹ * eta_pi) := by ring
      _ = (((B : ℝ) * Real.sqrt (M : ℝ)) * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) * eta_pi := by ring
      _ = 1 * eta_pi := by rw [mul_inv_cancel₀ hBM]
      _ = eta_pi := by ring

end V0024Cert
