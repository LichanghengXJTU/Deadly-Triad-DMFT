import DMFTFoundations

noncomputable section

namespace V0014Cert

open DMFTFoundations

theorem v0014_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (sig_pi sig_mu tau xi gamma : ℝ)
    (Xhat : Param4) (next_step : Param4 → Param4) (G : Param4 → Param4 → ℝ)
    (w w_R : Vec) (phi : ℕ → Vec) (s s_next : ℕ)
    (cw c_pi c_eta k_c k_a rho Delta R_act f_e f_ep i_src : ℝ)
    (phi_s psi_s psi_p psi_mu : Vec)
    (kw : ℝ) (hkw : kw = Real.sqrt (B : ℝ) * cw) :
    (dirac_eval Xhat (fun y1 => dirac_eval (next_step y1) (fun y2 => G y1 y2)) =
      G Xhat (next_step Xhat)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (dot N (fun j => (cw * k_c * rho * Delta) * phi_s j) phi_s =
      cw * k_c * rho * Delta * dot N phi_s phi_s) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / sig_pi ^ 2) ∧
    (dot M (fun j => (c_pi * k_a * force_pi sig_pi rho Delta R_act) * psi_s j) psi_s =
      (c_pi * k_a * rho * Delta * R_act / sig_pi ^ 2) * dot M psi_s psi_s) ∧
    (dot M (fun j => (c_eta * (i_src + gamma * rho * f_e - f_ep)) * psi_p j) psi_p =
      c_eta * i_src * dot M psi_p psi_p +
        c_eta * gamma * rho * f_e * dot M psi_p psi_p -
        c_eta * f_ep * dot M psi_p psi_p) ∧
    (dot M (fun _ => (0 : ℝ)) psi_mu = 0) ∧
    (kw ^ 2 = (B : ℝ) * cw ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination Xhat next_step G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact dot_scale_l N (cw * k_c * rho * Delta) phi_s phi_s
  · rfl
  · rw [dot_scale_l M (c_pi * k_a * force_pi sig_pi rho Delta R_act) psi_s psi_s]
    unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · rw [dot_scale_l M (c_eta * (i_src + gamma * rho * f_e - f_ep)) psi_p psi_p]
    ring
  · exact dot_zero_l M psi_mu
  · have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hBsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt hB0
    rw [hkw]
    calc
      (Real.sqrt (B : ℝ) * cw) ^ 2 = Real.sqrt (B : ℝ) ^ 2 * cw ^ 2 := by ring
      _ = (B : ℝ) * cw ^ 2 := by rw [hBsq]

end V0014Cert
